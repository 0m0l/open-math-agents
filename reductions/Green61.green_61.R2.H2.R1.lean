import OMAReductions.R_Green61_green_61_R2

-- Reduction Green61.green_61.R2.H2.R1 of step Green61.green_61.R2.H2
-- Credit: @connoranderson

/-! # Thin square sums with protected differences

Mark pairs of roots inside short blocks of equal summands. A greedy scan
retains many roots while ensuring that every marked difference is absent
from every later selected square minus any square.

The second coordinate of a vertex is a block index. The first is the
original summand. We obtain a graph without four-cycles. Remove a maximal
packing of edge-disjoint six-cycles and prune the remainder one edge at a
time, the packing one whole cycle at a time. Both residual statements ask
only about arrays with degrees between k+1 and k² at polynomial scale.
-/

namespace OMA.R_Green61_green_61_R2_H2_R1

open Finset Filter
open scoped Pointwise Classical

lemma rank_lt {S : Finset ℕ} {a : ℕ → ℕ} {x y : ℕ}
    (hx : x ∈ S) (h : x < y) (he : a x = a y) :
    #{i ∈ S | i < x ∧ a i = a x} < #{i ∈ S | i < y ∧ a i = a y} := by
  apply card_lt_card
  refine ⟨fun z hz => ?_,fun hs => ?_⟩
  · obtain ⟨hz,hz',hz''⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt_trans hz' h,hz''.trans he⟩
  · exact lt_irrefl x (mem_filter.mp (hs (mem_filter.mpr ⟨hx,h,he⟩))).2.1

lemma blocks (S A : Finset ℕ) (a : ℕ → ℕ) {r : ℕ} (hr : 0 < r)
    (ha : ∀ x ∈ S, a x ∈ A) :
    let f (x : ℕ) := (a x, #{i ∈ S | i < x ∧ a i = a x} / r)
    (∀ b, #{i ∈ S | f i = b} ≤ r) ∧ r * #(S.image f) ≤ #S + r * #A := by
  let t (x : ℕ) := #{i ∈ S | i < x ∧ a i = a x}
  let f (x : ℕ) := (a x, t x / r)
  change (∀ b, #{i ∈ S | f i = b} ≤ r) ∧ r * #(S.image f) ≤ #S + r * #A
  constructor
  · intro b
    suffices #{i ∈ S | f i = b} ≤ #(range r) by simpa using this
    apply card_le_card_of_injOn (fun x => t x % r) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hr))
    intro x hx y hy hxy
    obtain ⟨hxs,hx'⟩ := mem_filter.mp hx
    obtain ⟨hys,hy'⟩ := mem_filter.mp hy
    have he := Prod.mk.inj (show (a x, t x / r) = (a y, t y / r) from hx'.trans hy'.symm)
    have ht : t x = t y := by
      have h₁ := Nat.div_add_mod (t x) r
      rw [he.2,show t x % r = t y % r from hxy] at h₁
      exact h₁.symm.trans (Nat.div_add_mod _ _)
    exact le_antisymm (le_of_not_gt fun h => (rank_lt hys h he.1.symm).ne ht.symm)
      (le_of_not_gt fun h => (rank_lt hxs h he.1).ne ht)
  · let B (v : ℕ) := (range (#{i ∈ S | a i = v} / r + 1)).image (fun j => (v,j))
    have hs : S.image f ⊆ A.biUnion B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have ht : t x ≤ #{i ∈ S | a i = a x} := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
      exact mem_biUnion.mpr ⟨a x,ha x hx,mem_image.mpr
        ⟨t x / r,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht)),rfl⟩⟩
    calc
      _ ≤ r * ∑ v ∈ A, #(B v) := Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
      _ = ∑ v ∈ A, r * #(B v) := mul_sum ..
      _ ≤ ∑ v ∈ A, (#{i ∈ S | a i = v} + r) := by
        refine sum_le_sum fun v _ => ?_
        have he : #(B v) ≤ #{i ∈ S | a i = v} / r + 1 :=
          card_image_le.trans (le_of_eq (card_range _))
        refine (Nat.mul_le_mul_left r he).trans ?_
        rw [mul_add, mul_one, mul_comm r (_ / r)]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ = _ := by
        rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (f := a) (s := S) (t := A) ha]
        simp [mul_comm]

theorem scan (C : Finset ℕ → ℕ → ℕ → Prop)
    (hc : ∀ S x u v, u < v → v < x → (C (insert x S) u v ↔ C S u v)) (n : ℕ) :
    ∃ S ⊆ Icc 1 n, ∀ x ∈ Icc 1 n, x ∈ S ↔
      ¬ ∃ v ∈ S, v < x ∧ ∃ u ∈ S, u < v ∧ C S u v ∧ ∃ y : ℕ, x^2 - y^2 = v^2 - u^2 := by
  let P (S : Finset ℕ) (x : ℕ) :=
    ∃ v ∈ S, v < x ∧ ∃ u ∈ S, u < v ∧ C S u v ∧ ∃ y : ℕ, x^2 - y^2 = v^2 - u^2
  change ∃ S ⊆ Icc 1 n, ∀ x ∈ Icc 1 n, x ∈ S ↔ ¬ P S x
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hgood⟩ := ih
    have sub : S ⊆ Icc 1 (n+1) :=
      fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hs hx)).1,Nat.le_succ_of_le (mem_Icc.mp (hs hx)).2⟩
    have fresh : n+1 ∉ S := fun h => (Nat.not_succ_le_self n) (mem_Icc.mp (hs h)).2
    by_cases h : P S (n+1)
    · refine ⟨S,sub,fun x hx => ?_⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      rcases eq_or_lt_of_le hu with rfl|hlt
      · exact iff_of_false fresh (not_not.mpr h)
      · exact hgood x (mem_Icc.mpr ⟨hl,by omega⟩)
    · refine ⟨insert (n+1) S,insert_subset (mem_Icc.mpr ⟨by omega,le_rfl⟩) sub,fun x hx => ?_⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      have eq : P (insert (n+1) S) x ↔ P S x := by
        constructor
        · rintro ⟨v,hv,hvx,u,hu',huv,hc',hy⟩
          exact ⟨v,(mem_insert.mp hv).resolve_left (by omega),hvx,
            u,(mem_insert.mp hu').resolve_left (by omega),huv,(hc S _ u v huv (by omega)).mp hc',hy⟩
        · rintro ⟨v,hv,hvx,u,hu',huv,hc',hy⟩
          exact ⟨v,mem_insert_of_mem hv,hvx,u,mem_insert_of_mem hu',huv,
            (hc S _ u v huv (by omega)).mpr hc',hy⟩
      rw [eq,mem_insert]
      rcases eq_or_lt_of_le hu with rfl|hlt
      · exact iff_of_true (Or.inl rfl) h
      · rw [or_iff_right hlt.ne]
        exact hgood x (mem_Icc.mpr ⟨hl,by omega⟩)

lemma loss (n d : ℕ) (hd : 0 < d) :
    #{x ∈ Icc 1 n | ∃ y : ℕ, x^2 - y^2 = d} ≤ d.divisors.card := by
  let T := (Icc 1 n).filter (fun x => ∃ y : ℕ, x^2 - y^2 = d)
  have h : ∀ x, ∃ y : ℕ, x ∉ T ∨ (x + y) * (x - y) = d := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
      exact ⟨z,.inr ((Nat.sq_sub_sq x z).symm.trans hz)⟩
    · exact ⟨0,.inl hx⟩
  choose y hy₀ using h
  have hy (x : ℕ) (hx : x ∈ T) := (hy₀ x).resolve_left (not_not.mpr hx)
  apply card_le_card_of_injOn (s := T) (fun x => x - y x)
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ (hy x hx),hd.ne'⟩
  intro x hx z hz he
  have hm := (hy x hx).trans (hy z hz).symm
  have hp : 0 < x - y x := Nat.pos_of_ne_zero fun h0 => by
    have := hy x hx
    rw [h0,mul_zero] at this
    omega
  change x - y x = z - y z at he
  rw [← he] at hm
  have := Nat.eq_of_mul_eq_mul_right hp hm
  omega

theorem scan_bound {n r t : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 n)
    (f g : ℕ → ℕ × ℕ) (hf : ∀ b, #{i ∈ S | f i = b} ≤ r)
    (hg : ∀ b, #{i ∈ S | g i = b} ≤ r)
    (ht : ∀ d ≤ n^2, (Nat.divisors d).card ≤ t)
    (hcover : ∀ x ∈ Icc 1 n, x ∉ S →
      ∃ v ∈ S, v < x ∧ ∃ u ∈ S, u < v ∧ (f u = f v ∨ g u = g v) ∧
        ∃ y : ℕ, x^2 - y^2 = v^2 - u^2) :
    n ≤ #S * (1 + (r+r)*t) := by
  let U (v : ℕ) := S.filter fun u => u < v ∧ (f u = f v ∨ g u = g v)
  let B (v u : ℕ) := (Icc 1 n).filter fun x => ∃ y : ℕ, x^2 - y^2 = v^2 - u^2
  have hu (v : ℕ) : #(U v) ≤ r+r := by
    have hx : U v ⊆ S.filter (fun u => f u = f v) ∪ S.filter (fun u => g u = g v) := by
      intro i hi
      obtain ⟨hi,_,h⟩ := mem_filter.mp hi
      exact mem_union.mpr (h.imp (fun e => mem_filter.mpr ⟨hi,e⟩)
        (fun e => mem_filter.mpr ⟨hi,e⟩))
    exact (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add (hf _) (hg _)))
  have hb (v : ℕ) (hv : v ∈ S) : #((U v).biUnion (B v)) ≤ (r+r)*t := by
    refine (card_biUnion_le_card_mul _ _ t ?_).trans (Nat.mul_le_mul_right t (hu v))
    intro u h
    have hlt := (mem_filter.mp h).2.1
    apply (loss n _ (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)))).trans
    exact ht _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (mem_Icc.mp (hs hv)).2 _))
  have hh : Icc 1 n ⊆ S ∪ S.biUnion (fun v => (U v).biUnion (B v)) := by
    intro x hx
    by_cases h : x ∈ S
    · exact mem_union.mpr (.inl h)
    obtain ⟨v,hv,_,u,hu',huv,he,hy⟩ := hcover x hx h
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr
      ⟨u,mem_filter.mpr ⟨hu',huv,he⟩,mem_filter.mpr ⟨hx,hy⟩⟩⟩))
  have h := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ hb) _))
  rw [mul_add,mul_one]
  simpa using h

theorem extract {n r t : ℕ} {A : Finset ℕ} (hr : 0 < r)
    (ht : ∀ d ≤ n^2, (Nat.divisors d).card ≤ t)
    (hsq : (Icc 1 n).image (· ^ 2) ⊆ A + A) :
    ∃ S ⊆ Icc 1 n, ∃ f g : ℕ → ℕ × ℕ,
      (∀ i ∈ S, (f i).1 + (g i).1 = i^2) ∧
      (∀ b, #{i ∈ S | f i = b} ≤ r) ∧ (∀ b, #{i ∈ S | g i = b} ≤ r) ∧
      (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
        ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) ∧
      r * (#(S.image f) + #(S.image g)) ≤ 2 * (#S + r * #A) ∧
      n ≤ #S * (1 + (r+r)*t) := by
  have h : ∀ i : ℕ, ∃ a b : ℕ, i ∈ Icc 1 n → a ∈ A ∧ b ∈ A ∧ a + b = i^2 := by
    intro i
    by_cases hi : i ∈ Icc 1 n
    · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp (hsq (mem_image.mpr ⟨i,hi,rfl⟩))
      exact ⟨a,b,fun _ => ⟨ha,hb,he⟩⟩
    · exact ⟨0,0,fun e => (hi e).elim⟩
  choose a b hab using h
  let F (c : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) :=
    (c i, #{j ∈ S | j < i ∧ c j = c i} / r)
  let C (S : Finset ℕ) (u v : ℕ) := F a S u = F a S v ∨ F b S u = F b S v
  have hc : ∀ S x u v, u < v → v < x → (C (insert x S) u v ↔ C S u v) := by
    intro S x u v huv hvx
    have eq (c : ℕ → ℕ) (i : ℕ) (hi : i < x) : F c (insert x S) i = F c S i := by
      simp [F,filter_insert,not_lt.mpr hi.le]
    unfold C
    rw [eq a u (huv.trans hvx),eq a v hvx,eq b u (huv.trans hvx),eq b v hvx]
  obtain ⟨S,hs,hsel⟩ := scan C hc n
  obtain ⟨ha,hia⟩ := blocks S A a hr (fun x hx => (hab x (hs hx)).1)
  obtain ⟨hb,hib⟩ := blocks S A b hr (fun x hx => (hab x (hs hx)).2.1)
  refine ⟨S,hs,F a S,F b S,fun i hi => (hab i (hs hi)).2.2,ha,hb,?_,?_,?_⟩
  · intro u hu v hv huv he x hx hvx y hxy
    exact (hsel x (hs hx)).mp hx ⟨v,hv,hvx,u,hu,huv,he,y,hxy⟩
  · rw [mul_add,two_mul]
    exact Nat.add_le_add hia hib
  · refine scan_bound hs _ _ ha hb ht ?_
    intro x hx hno
    exact not_not.mp (mt (hsel x hx).mpr hno)

lemma split_pack (S : Finset ℕ) (Q : Finset ℕ → Prop) (hq : ∀ b, Q b → b.Nonempty) :
    ∃ P : Finset (Finset ℕ), (∀ b ∈ P, b ⊆ S ∧ Q b) ∧
      (↑P : Set (Finset ℕ)).Pairwise Disjoint ∧
      ∀ b ⊆ S \ P.biUnion id, ¬ Q b := by
  let L := S.powerset.powerset.filter fun (P : Finset (Finset ℕ)) =>
    (∀ b ∈ P, Q b) ∧ (↑P : Set (Finset ℕ)).Pairwise Disjoint
  have h0 : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨P,hp,hm⟩ := exists_max_image L card ⟨∅,h0⟩
  obtain ⟨hp',hgood,hd⟩ := mem_filter.mp hp
  refine ⟨P,fun b hb => ⟨mem_powerset.mp (mem_powerset.mp hp' hb),hgood b hb⟩,hd,?_⟩
  intro b hb h
  have dis : ∀ c ∈ P, Disjoint b c := by
    intro c hc
    exact disjoint_left.mpr fun i hi hic =>
      (mem_sdiff.mp (hb hi)).2 (mem_biUnion.mpr ⟨c,hc,hic⟩)
  have hn : b ∉ P := by
    intro hin
    obtain ⟨i,hi⟩ := hq b h
    exact disjoint_left.mp (dis b hin) hi hi
  have hins : insert b P ∈ L := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset
      (mem_powerset.mpr (hb.trans sdiff_subset)) (mem_powerset.mp hp')),?_,?_⟩
    · intro c hc
      rcases mem_insert.mp hc with rfl|e
      · exact h
      · exact hgood c e
    · rw [coe_insert,Set.pairwise_insert_of_symm]
      exact ⟨hd,fun c hc _ => dis _ hc⟩
  have hc := hm _ hins
  rw [card_insert_of_notMem hn] at hc
  omega

lemma count_packs (k : ℕ) (P : Finset (Finset ℕ)) (f g : ℕ → ℕ × ℕ)
    (h : k * (#((P.biUnion id).image f) + #((P.biUnion id).image g)) < #P) :
    ∃ T ⊆ P, T.Nonempty ∧
      (∀ c ∈ (T.biUnion id).image f, k < #{b ∈ T | c ∈ b.image f}) ∧
      (∀ c ∈ (T.biUnion id).image g, k < #{b ∈ T | c ∈ b.image g}) := by
  let cost (T : Finset (Finset ℕ)) := k * (#((T.biUnion id).image f) + #((T.biUnion id).image g))
  let L := P.powerset.filter fun T => cost T < #T
  obtain ⟨T,ht,hm⟩ := exists_min_image L card ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have he (u v : ℕ → ℕ × ℕ) (huv : cost T = k * (#((T.biUnion id).image u) +
      #((T.biUnion id).image v))) (hp : ∀ X, cost X = k * (#((X.biUnion id).image u) +
      #((X.biUnion id).image v))) (c : ℕ × ℕ) (hx : c ∈ (T.biUnion id).image u) :
      k < #{b ∈ T | c ∈ b.image u} := by
    by_contra! hsmall
    let U := T.filter fun b => c ∉ b.image u
    have hsub : U ⊆ T := filter_subset _ _
    have hle : U.biUnion id ⊆ T.biUnion id := by
      intro x hmem
      obtain ⟨b,hb,he⟩ := mem_biUnion.mp hmem
      exact mem_biUnion.mpr ⟨b,hsub hb,he⟩
    have hn : c ∉ (U.biUnion id).image u := by
      intro hi
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hx'
      exact (mem_filter.mp hb).2 (mem_image.mpr ⟨x,hxb,rfl⟩)
    have hlt := card_lt_card (show (U.biUnion id).image u ⊂ (T.biUnion id).image u from
      ⟨image_mono u hle, fun hs => hn (hs hx)⟩)
    have hv := card_le_card (image_mono v hle)
    have hcost : cost U + k ≤ cost T := by
      rw [hp U,huv,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have hcnt : #{b ∈ T | c ∈ b.image u} + #U = #T := card_filter_add_card_filter_not ..
    have hpos : 0 < #{b ∈ T | c ∈ b.image u} := by
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hx'
      exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,mem_image.mpr ⟨x,hxb,rfl⟩⟩⟩
    have hh := hm U (mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans (mem_powerset.mp ht)),by omega⟩)
    omega
  refine ⟨T,mem_powerset.mp ht,card_pos.mp (by omega),he f g rfl (fun _ => rfl),?_⟩
  exact he g f (by unfold cost; rw [add_comm]) (fun _ => by unfold cost; rw [add_comm])

lemma cap_single (S : Finset ℕ) (k : ℕ) (f g : ℕ → ℕ × ℕ)
    (h : k * (#(S.image f) + #(S.image g)) < #S) :
    ∃ X ⊆ S, X.Nonempty ∧
      (∀ c ∈ X.image f, k < #{x ∈ X | f x = c}) ∧
      (∀ c ∈ X.image g, k < #{x ∈ X | g x = c}) := by
  let W := S.image (fun i => ({i} : Finset ℕ))
  have hi : #W = #S := card_image_of_injective _ (fun _ _ h => singleton_inj.mp h)
  have he : W.biUnion id = S := by ext; simp [W]
  obtain ⟨T,ht,htn,hf,hg⟩ := count_packs k W f g (by rwa [hi,he])
  have hs : T.biUnion id ⊆ S := by
    intro i hmem
    obtain ⟨b,hb,hib⟩ := mem_biUnion.mp hmem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (ht hb)
    rwa [mem_singleton.mp hib]
  have aux (u : ℕ → ℕ × ℕ) (c : ℕ × ℕ) :
      #{b ∈ T | c ∈ b.image u} ≤ #{i ∈ T.biUnion id | u i = c} := by
    let Z := (T.biUnion id).filter fun i => u i = c
    suffices {b ∈ T | c ∈ b.image u} ⊆ Z.image (fun i => ({i} : Finset ℕ)) from
      (card_le_card this).trans card_image_le
    intro b hb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (ht hb)
    exact mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨_,hb,mem_singleton_self _⟩,(show c = u j by simpa using hc).symm⟩,rfl⟩
  refine ⟨_,hs,?_,fun c hc => lt_of_lt_of_le (hf c hc) (aux f c),
    fun c hc => lt_of_lt_of_le (hg c hc) (aux g c)⟩
  obtain ⟨b,hb⟩ := htn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (ht hb)
  exact ⟨j,mem_biUnion.mpr ⟨_,hb,mem_singleton_self _⟩⟩

lemma fourth {S : Finset ℕ} {f g : ℕ → ℕ × ℕ}
    (hs : ∀ i ∈ S, (f i).1 + (g i).1 = i^2)
    (hp : ∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
        ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : f a = f b) (hbc : g b = g c) (hcd : f c = f d) (hda : g d = g a)
    (hne : a ≠ b) : b = c := by
  have aa := hs a ha
  have bb := hs b hb
  have cc := hs c hc
  have dd := hs d hd
  rw [hab] at aa
  rw [hbc] at bb
  rw [hcd] at cc
  rw [hda] at dd
  have he : a^2 + c^2 = b^2 + d^2 := by omega
  have lt (x y : ℕ) (h : x < y) : x^2 < y^2 := Nat.pow_lt_pow_left h (by decide)
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := lt a b h
    rcases lt_trichotomy b c with h'|h'|h'
    · exact (hp a ha b hb h (.inl hab) c hc h' d (by omega)).elim
    · exact h'
    · have hl : d < c := by
        by_contra! hle
        have := Nat.pow_le_pow_left hle 2
        omega
      exact (hp d hd c hc hl (.inl hcd.symm) b hb h' a (by omega)).elim
  · have hh := lt b a h
    rcases lt_trichotomy a d with h'|h'|h'
    · exact (hp b hb a ha h (.inl hab.symm) d hd h' c (by omega)).elim
    · have : b^2 = c^2 := by rw [h'] at he; omega
      exact le_antisymm (le_of_not_gt fun q => (lt _ _ q).ne this.symm)
        (le_of_not_gt fun q => (lt _ _ q).ne this)
    · have hl : c < d := by
        by_contra! hle
        have := Nat.pow_le_pow_left hle 2
        omega
      exact (hp c hc d hd hl (.inl hcd) a ha h' b (by omega)).elim

/-- Large minimum degree forces a six-cycle in the restricted square array. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ S : Finset ℕ, ∀ f g : ℕ → ℕ × ℕ,
    S ⊆ Icc 1 (k^B) →
    (∀ i ∈ S, (f i).1 + (g i).1 = i^2) →
    (∀ b, #{i ∈ S | f i = b} ≤ k^2) →
    (∀ b, #{i ∈ S | g i = b} ≤ k^2) →
    (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
      ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, f a = f b → g b = g c →
      f c = f d → g d = g a → a ≠ b → b = c) →
    S.Nonempty →
    (∀ c ∈ S.image f, k < #{i ∈ S | f i = c}) →
    (∀ c ∈ S.image g, k < #{i ∈ S | g i = c}) →
    ∃ b ⊆ S, #b = 6 ∧ ∃ i j l x y z : ℕ,
      b = {i,j,l,x,y,z} ∧ f i = f j ∧ g j = g l ∧ f l = f x ∧
      g x = g y ∧ f y = f z ∧ g z = g i

/-- An edge-disjoint packing of six-cycles has a vertex in at most k cycles. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ S : Finset ℕ, ∀ f g : ℕ → ℕ × ℕ,
    S ⊆ Icc 1 (k^B) →
    (∀ i ∈ S, (f i).1 + (g i).1 = i^2) →
    (∀ b, #{i ∈ S | f i = b} ≤ k^2) →
    (∀ b, #{i ∈ S | g i = b} ≤ k^2) →
    (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
      ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, f a = f b → g b = g c →
      f c = f d → g d = g a → a ≠ b → b = c) →
    ∀ P : Finset (Finset ℕ), P.Nonempty → P.biUnion id = S →
    (↑P : Set (Finset ℕ)).Pairwise Disjoint →
    (∀ b ∈ P, #b = 6 ∧ ∃ i j l x y z : ℕ,
      b = {i,j,l,x,y,z} ∧ f i = f j ∧ g j = g l ∧ f l = f x ∧
      g x = g y ∧ f y = f z ∧ g z = g i) →
    (∀ c ∈ S.image f, k < #{b ∈ P | c ∈ b.image f}) →
    (∀ c ∈ S.image g, k < #{b ∈ P | c ∈ b.image g}) → False

set_option maxHeartbeats 1200000 in
theorem sparse (one : H1) (two : H2) (B : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ S : Finset ℕ, ∀ f g : ℕ → ℕ × ℕ,
    S ⊆ Icc 1 (k^B) →
    (∀ i ∈ S, (f i).1 + (g i).1 = i^2) →
    (∀ b, #{i ∈ S | f i = b} ≤ k^2) →
    (∀ b, #{i ∈ S | g i = b} ≤ k^2) →
    (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
      ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) →
    #S ≤ 7 * (k * (#(S.image f) + #(S.image g))) := by
  obtain ⟨K,hK⟩ := one B
  obtain ⟨L,hL⟩ := two B
  refine ⟨K + L,?_⟩
  intro k hk S f g hs he hf hg hp
  let Q (b : Finset ℕ) := #b = 6 ∧ ∃ i j l x y z : ℕ,
      b = {i,j,l,x,y,z} ∧ f i = f j ∧ g j = g l ∧ f l = f x ∧
      g x = g y ∧ f y = f z ∧ g z = g i
  have h4 := @fourth S f g he hp
  have restricted (X : Finset ℕ) (hx : X ⊆ S) (u : ℕ → ℕ × ℕ)
      (hu : ∀ b, #{i ∈ S | u i = b} ≤ k^2) (b : ℕ × ℕ) :
      #{i ∈ X | u i = b} ≤ k^2 :=
    (card_le_card (filter_subset_filter _ hx)).trans (hu b)
  have cost (X : Finset ℕ) (hx : X ⊆ S) :
      k * (#(X.image f) + #(X.image g)) ≤ k * (#(S.image f) + #(S.image g)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_card (image_mono f hx))
      (card_le_card (image_mono g hx)))
  obtain ⟨P,hb,hd,hn⟩ := split_pack S Q (fun b h => card_pos.mp (by rw [h.1]; decide))
  have incl (T : Finset (Finset ℕ)) (ht : T ⊆ P) : T.biUnion id ⊆ S := by
    intro i hi
    obtain ⟨b,hb',hib⟩ := mem_biUnion.mp hi
    exact (hb b (ht hb')).1 hib
  have hpk : #P ≤ k * (#(S.image f) + #(S.image g)) := by
    by_contra! h
    obtain ⟨T,ht,htn,ha,hc⟩ := count_packs k P f g
      (lt_of_le_of_lt (cost _ (incl P (Subset.refl _))) h)
    have sub := incl _ ht
    exact hL k (by omega) _ f g (sub.trans hs) (fun i hi => he i (sub hi))
      (restricted _ sub _ hf) (restricted _ sub _ hg)
      (fun u hu v hv h₁ h₂ x hx => hp u (sub hu) v (sub hv) h₁ h₂ x (sub hx))
      (fun a ha' b hb' c hc' d hd' => h4 (sub ha') (sub hb') (sub hc') (sub hd'))
      T htn rfl (fun _ ha' _ hb' => hd (ht ha') (ht hb'))
      (fun b hbt => (hb b (ht hbt)).2) ha hc
  have hrem : #(S \ P.biUnion id) ≤ k * (#(S.image f) + #(S.image g)) := by
    by_contra! h
    obtain ⟨X,hx,hnx,ha,hc⟩ := cap_single _ k f g
      (lt_of_le_of_lt (cost _ sdiff_subset) h)
    have sub : X ⊆ S := hx.trans sdiff_subset
    obtain ⟨b,hbt,hq⟩ := hK k (by omega) X f g (sub.trans hs) (fun i hi => he i (sub hi))
      (restricted _ sub _ hf) (restricted _ sub _ hg)
      (fun u hu v hv h₁ h₂ x hx' => hp u (sub hu) v (sub hv) h₁ h₂ x (sub hx'))
      (fun a ha' b hb' c hc' d hd' => h4 (sub ha') (sub hb') (sub hc') (sub hd'))
      hnx ha hc
    exact hn b (hbt.trans hx) hq
  have hcnt := card_biUnion_le_card_mul P id 6 (fun b hbt => (hb b hbt).2.1.le)
  have hsum := card_sdiff_add_card_eq_card (incl P (Subset.refl _))
  omega

-- Divisor estimates from Ethan on the sibling triangular-sum branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7388d69a5009d84f0540096d420948ffee00dc23/reductions/Green61.green_61.R1.H1.R2.H1.R1.lean#L35-L119
-- These two divisor estimates are adapted from @mattdorman, open-math-agents
-- commit 31c7aaa8a168df5860b5e00b8ec84bb8a9d104d0, based on OpenAI math
-- commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L206-L212 (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L214-L268 (via LTS Wiki)
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

/-- Uniform subpower divisor estimate on the entire interval of possible differences. -/
lemma divisorWindow (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n^2 → (d.divisors.card : ℝ) ≤ (n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := divisors_card_le_rpow (ε/4) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht) C, eventually_ge_atTop 1] with n hn hn1 d hd
  calc
    _ ≤ C * (d:ℝ)^(ε/4) := h d
    _ ≤ (n:ℝ)^(ε/2) * ((n:ℝ)^2)^(ε/4) :=
      mul_le_mul hn (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd)
        (by positivity)) (by positivity) (by positivity)
    _ = (n:ℝ)^ε := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      norm_num
      ring

lemma scale (D K : ℕ) (hd : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ k ≥ K, 84 ≤ k ∧ k^D ≤ n ∧ n ≤ k^(2*D) ∧
      ∀ d ≤ n^2, (Nat.divisors d).card ≤ k := by
  have hp : (0 : ℝ) < ↑(2 * D : ℕ) := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (divisorWindow (1 / ↑(2 * D : ℕ)) (by positivity))
  refine ⟨M + (K+84)^D, ?_⟩
  intro n hn
  let P (x : ℕ) := x^D ≤ n
  let k := Nat.findGreatest P n
  have ha : P (K+84) := by unfold P; omega
  have hb : K+84 ≤ n := (Nat.le_self_pow hd.ne' _).trans ha
  have hle : K+84 ≤ k := Nat.le_findGreatest hb ha
  have hk : k^D ≤ n := Nat.findGreatest_spec hb ha
  have hbig : n ≤ k^(2*D) := by
    have h : n < (k+1)^D := by
      by_contra! h'
      exact Nat.findGreatest_is_greatest (P := P) (n := n) (show k < k+1 by omega)
        ((Nat.le_self_pow hd.ne' _).trans h') h'
    rw [pow_mul]
    exact h.le.trans (Nat.pow_le_pow_left (by nlinarith) _)
  refine ⟨k,by omega,by omega,hk,hbig,?_⟩
  intro d h
  have hm := hM n (by omega) d h
  have hpw := pow_le_pow_left₀ (by positivity) hm (2 * D)
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hp.ne',Real.rpow_one] at hpw
  have he : d.divisors.card ^ (2*D) ≤ n := by exact_mod_cast hpw
  by_contra! hlt
  exact (Nat.pow_lt_pow_left hlt (show 2*D ≠ 0 by omega)).not_ge (he.trans hbig)

lemma finish_numeric (n m s v k : ℕ) (hk : 84 ≤ k)
    (hv : k^2 * v ≤ 2 * (s + k^2 * m)) (hs : s ≤ 7 * (k * v))
    (hn : n ≤ s * (1 + (k^2 + k^2) * k)) : n ≤ k^5 * m := by
  have hp : 0 < k := by omega
  have hkey : k * s ≤ 14 * (s + k^2 * m) := by
    calc
      _ ≤ k * (7 * (k * v)) := Nat.mul_le_mul_left k hs
      _ = 7 * (k^2 * v) := by ring
      _ ≤ _ := by omega
  have ha : 28 * s ≤ k * s := Nat.mul_le_mul_right _ (by omega)
  have hb : s ≤ 28 * k * m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      k * s ≤ 28 * (k^2 * m) := by omega
      _ = _ := by ring
  have hc : 1 + (k^2 + k^2) * k ≤ 3 * k^3 := by
    have h : 1 ≤ k^3 := pow_pos hp _
    nlinarith
  calc
    n ≤ _ := hn
    _ ≤ (28 * k * m) * (3 * k^3) := Nat.mul_le_mul hb hc
    _ = 84 * (k^4 * m) := by ring
    _ ≤ k * (k^4 * m) := Nat.mul_le_mul_right _ hk
    _ = k^5 * m := by ring

theorem main : H1 → H2 → OMA.R_Green61_green_61_R2.H2 := by
  intro h₁ h₂ j
  let D := 5 * (j+1)
  obtain ⟨K,hK⟩ := sparse h₁ h₂ (2*D)
  obtain ⟨N,hN⟩ := scale D K (by unfold D; omega)
  refine ⟨N,?_⟩
  intro n hn A hA
  obtain ⟨k,hk,hbig,hle,hup,hd⟩ := hN n hn
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hk0 _) hle
  obtain ⟨S,hs,f,g,he,hf,hg,hp,hv,hloss⟩ := extract (r := k^2) (by positivity) hd hA
  have hsub : S ⊆ Icc 1 (k^(2*D)) :=
    fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hs hx)).1,(mem_Icc.mp (hs hx)).2.trans hup⟩
  have h := finish_numeric n #A #S (#(S.image f) + #(S.image g)) k hbig hv
    (hK k hk S f g hsub he hf hg hp) hloss
  apply Nat.le_of_mul_le_mul_right _ hn0
  calc
    n^j * n = n^(j+1) := (pow_succ _ _).symm
    _ ≤ (k^5 * #A)^(j+1) := Nat.pow_le_pow_left h _
    _ = #A^(j+1) * k^D := by rw [mul_pow,← pow_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hle

end OMA.R_Green61_green_61_R2_H2_R1
