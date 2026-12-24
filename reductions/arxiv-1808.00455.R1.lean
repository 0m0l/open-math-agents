import OMAStatements.S_arxiv_1808_00455

/-!
A bounded sufficient condition for the hypergraph version of Mader's conjecture
(Tian et al., arXiv:1808.00455, Conjecture 2; compare the separator method of
Ma, Xie, Zheng, arXiv:2604.17038).

On W put d(W) = choose(|W|-k,r) - missing(W) - (|W|/k-2) choose(k,r).
We work in integer units D = k*d.
A positive parent above order 3k has a child at least half as large
with excess larger by at least one unit. This turns the unrestricted
order quantifier into a bounded rooted inequality for each fixed k,r.
-/
namespace OMA.R_arxiv_1808_00455_R1

open Finset OMA.S_arxiv_1808_00455

/-- Strict binomial slope below k. -/
def H1 : Prop :=
  ∀ k r a : ℕ, 2 ≤ r → r ≤ k → 0 < a → a < k →
    k * a.choose r + 1 ≤ a * k.choose r

/-- Local rooted inequality. Only vertices of W matter. With T of size k,
a positive excess over the proposed bound must be strictly smaller than
the number of edges on T. We need this only up to the displayed order. -/
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ W : Finset (Fin n), 2*k ≤ W.card →
      W.card ≤ 3*k*2^(k*k.choose r) → ∀ T ⊆ W, T.card = k →
      let excess := (k : ℝ) *
        (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
        ((W.card : ℝ) - 2*k) * k.choose r
      0 < excess → excess + 1 ≤ (k : ℝ) * (T.powersetCard r ∩ E).card

section
variable {n k r : ℕ} {E : Finset (Finset (Fin n))}

/-- Pad a cut to exactly k vertices keeping two disconnected vertices. -/
theorem split_cut (hk : 2 ≤ k) (bad : ¬ KbarGt E k)
    (W : Finset (Fin n)) (hw : 2*k ≤ W.card) :
    ∃ S A B : Finset (Fin n), S.card = k ∧ A.Nonempty ∧ B.Nonempty ∧
      S ⊆ W ∧ A ∪ B = W \ S ∧ Disjoint A B ∧
      ∀ e ∈ E, e ⊆ W \ S → e ⊆ A ∨ e ⊆ B := by
  classical
  let F := E.filter (fun e => e ⊆ W)
  have ex : ∃ X, IsCut W F X ∧ X.card ≤ k := by
    by_contra! h
    exact bad ⟨W,F,filter_subset _ _,fun _ he => (mem_filter.mp he).2,
      fun X hx => h X hx,fun _ => by omega⟩
  obtain ⟨X,⟨hx,hn⟩,hs⟩ := ex
  unfold Conn at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,hno⟩ := hn
  let R := fun a b => ∃ e ∈ F.filter (fun e => e ⊆ W \ X), a ∈ e ∧ b ∈ e
  have suv : X ⊆ W \ {u,v} := by
    intro x h
    refine mem_sdiff.mpr ⟨hx h,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (mem_sdiff.mp hu).2 h
    · exact (mem_sdiff.mp hv).2 h
  have large : k ≤ (W \ {u,v}).card := by
    have le : W.card ≤ (W \ {u,v}).card + (insert u ({v} : Finset (Fin n))).card := card_le_card_sdiff_add_card
    have h2 : (insert u ({v} : Finset (Fin n))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨S,hxs,hsw,hkS⟩ := exists_subsuperset_card_eq suv hs large
  let A := (W \ S).filter (Relation.ReflTransGen R u)
  let B := (W \ S) \ A
  have keep : ∀ x ∈ W \ S, x ∈ W \ X := by
    intro x h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hx' => (mem_sdiff.mp h).2 (hxs hx')⟩
  have keepp : ∀ x ∈ ({u,v} : Finset (Fin n)), x ∈ W → x ∈ W \ S :=
    fun x h hxw => mem_sdiff.mpr ⟨hxw,fun h' => (mem_sdiff.mp (hsw h')).2 h⟩
  have ha : A.Nonempty :=
    ⟨u,mem_filter.mpr ⟨keepp u (by simp) (mem_sdiff.mp hu).1,.refl⟩⟩
  have hb : B.Nonempty := ⟨v,mem_sdiff.mpr
    ⟨keepp v (by simp) (mem_sdiff.mp hv).1,fun hv' => hno (mem_filter.mp hv').2⟩⟩
  refine ⟨S,A,B,hkS,ha,hb,fun _ h => (mem_sdiff.mp (hsw h)).1,?_,disjoint_sdiff,?_⟩
  · rw [union_comm]
    exact sdiff_union_of_subset (filter_subset _ _)
  intro e he hes
  by_cases ha' : ∃ x ∈ e, x ∈ A
  · obtain ⟨x,hx',hxa⟩ := ha'
    left
    intro y hy
    refine mem_filter.mpr ⟨hes hy, Relation.ReflTransGen.tail (mem_filter.mp hxa).2 ?_⟩
    have heX : e ⊆ W \ X := fun z hz => keep z (hes hz)
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,fun _ h => (mem_sdiff.mp (hes h)).1⟩,
      heX⟩,hx',hy⟩
  · exact Or.inr fun y hy => mem_sdiff.mpr ⟨hes hy,fun hy' => ha' ⟨y,hy,hy'⟩⟩

theorem missed_cross {W S A B : Finset (Fin n)}
    (hs : S ⊆ W) (hu : A ∪ B = W \ S) (hd : Disjoint A B)
    (sep : ∀ e ∈ E, e ⊆ W \ S → e ⊆ A ∨ e ⊆ B) :
    ((S ∪ A).powersetCard r \ E).card + ((S ∪ B).powersetCard r \ E).card +
      (W \ S).card.choose r ≤ (W.powersetCard r \ E).card +
        (S.powersetCard r \ E).card + A.card.choose r + B.card.choose r := by
  let L := (S ∪ A).powersetCard r \ E
  let R := (S ∪ B).powersetCard r \ E
  let F := (W \ S).powersetCard r
  let I := A.powersetCard r ∪ B.powersetCard r
  have share : L ∩ R ⊆ S.powersetCard r \ E := by
    intro e he
    simp only [L,R,mem_sdiff,mem_inter,mem_powersetCard] at he ⊢
    refine ⟨⟨?_,he.1.1.2⟩,he.1.2⟩
    intro v hv
    rcases mem_union.mp (he.1.1.1 hv) with h|h
    · exact h
    rcases mem_union.mp (he.2.1.1 hv) with g|g
    · exact g
    exact (disjoint_left.mp hd h g).elim
  have keep : L ∪ R ⊆ W.powersetCard r \ E := by
    intro e he
    simp only [L,R,mem_union,mem_sdiff,mem_powersetCard] at he ⊢
    rcases he with h|h
    · exact ⟨⟨fun _ h' => (mem_union.mp (h.1.1 h')).elim (fun h => hs h)
        (fun g => (mem_sdiff.mp (show _ ∈ W \ S by rw [← hu]; exact mem_union_left _ g)).1),
        h.1.2⟩, h.2⟩
    · exact ⟨⟨fun _ h' => (mem_union.mp (h.1.1 h')).elim (fun h => hs h)
        (fun g => (mem_sdiff.mp (show _ ∈ W \ S by rw [← hu]; exact mem_union_right _ g)).1),
        h.1.2⟩, h.2⟩
  have combine : (L ∪ R) ∪ F ⊆ W.powersetCard r \ E ∪ I := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ (keep h)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    by_cases hE : e ∈ E
    · exact mem_union_right _ (mem_union.mpr ((sep e hE sub).imp
        (fun a => mem_powersetCard.mpr ⟨a,sz⟩) (fun b => mem_powersetCard.mpr ⟨b,sz⟩)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨fun _ h => (mem_sdiff.mp (sub h)).1,sz⟩,hE⟩)
  have both : (L ∪ R) ∩ F ⊆ I := by
    intro e he
    obtain ⟨a,b⟩ := mem_inter.mp he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp b
    have strip : ∀ T, e ∈ (S ∪ T).powersetCard r \ E → e ∈ T.powersetCard r := by
      intro T h
      refine mem_powersetCard.mpr ⟨fun v hv => ?_,sz⟩
      exact (mem_union.mp ((mem_powersetCard.mp (mem_sdiff.mp h).1).1 hv)).resolve_left
        (mem_sdiff.mp (sub hv)).2
    exact mem_union.mpr ((mem_union.mp a).imp (strip A) (strip B))
  have cov : (L ∪ R) ∪ (F \ I) ⊆ W.powersetCard r \ E := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact keep h
    exact (mem_union.mp (combine (mem_union_right _ (mem_sdiff.mp h).1))).resolve_right
      (mem_sdiff.mp h).2
  have dis : Disjoint (L ∪ R) (F \ I) := disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp g).2 (both (mem_inter.mpr ⟨h,(mem_sdiff.mp g).1⟩))
  have c := card_le_card cov
  rw [card_union_of_disjoint dis] at c
  have i : I.card ≤ A.card.choose r + B.card.choose r := by
    simpa only [card_powersetCard] using card_union_le (A.powersetCard r) (B.powersetCard r)
  have f : F.card = (W \ S).card.choose r := card_powersetCard _ _
  have sf : F.card ≤ (F \ I).card + I.card := card_le_card_sdiff_add_card
  have sc := card_le_card share
  have ce := card_union_add_card_inter L R
  change L.card + R.card + _ ≤ _
  omega

/- Above the base window the larger child has strictly larger excess.
An excess on fewer than 3k vertices starts with at most k choose(k,r) units. -/
set_option maxHeartbeats 2400000 in
theorem finite_window (num : H1) (localBound : H2) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (uniform : ∀ e ∈ E, e.card = r) (bad : ¬ KbarGt E k)
    (D : Finset (Fin n) → ℝ)
    (form : ∀ W, D W = (k : ℝ) *
        (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
        ((W.card : ℝ) - 2*k) * k.choose r)
    (W : Finset (Fin n)) (hw : 2*k ≤ W.card) (pos : 0 < D W) :
    r ≤ k ∧ (∃ j : ℕ, W.card ≤ 3*k*2^j ∧ D W + j ≤ ((k*k.choose r : ℕ) : ℝ)) ∧
    ∀ T ⊆ W, T.card = k → D W + 1 ≤ (k : ℝ) * (T.powersetCard r ∩ E).card := by
  classical
  let c : ℝ := k.choose r
  let K : ℝ := k
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have kp : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 ≤ K := Nat.cast_nonneg _
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    obtain ⟨S,A,B,hsk,ha,hb,hs,hu,hd,hsep⟩ := split_cut hk bad W hw
    let s : ℝ := K * (S.powersetCard r ∩ E).card
    have ns : 0 ≤ s := mul_nonneg hK (Nat.cast_nonneg _)
    have score : s + K * (S.powersetCard r \ E).card = K*c := by
      have h := card_sdiff_add_card_inter (S.powersetCard r) E
      rw [card_powersetCard,hsk,add_comm] at h
      unfold s c
      rw [← mul_add,← Nat.cast_add,h]
    have count : W.card = k + A.card + B.card := by
      have e := card_sdiff_add_card_eq_card hs
      rw [← hu,card_union_of_disjoint hd,hsk] at e
      omega
    have ca : A ⊆ W \ S := by rw [← hu]; exact subset_union_left
    have cb : B ⊆ W \ S := by rw [← hu]; exact subset_union_right
    have sides (T : Finset (Fin n)) (ht : T ⊆ W \ S) :
        (S ∪ T).card = k + T.card ∧ S ∪ T ⊆ W := by
      have dis : Disjoint S T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ht h')).2 h
      exact ⟨by rw [card_union_of_disjoint dis,hsk],
        union_subset hs fun _ h => (mem_sdiff.mp (ht h)).1⟩
    have small (T : Finset (Fin n)) (ht : T ⊆ W \ S) (pt : 0 < T.card)
        (htk : T.card < k) : D (S ∪ T) ≤ s ∧ (r ≤ k → D (S ∪ T) + 1 ≤ s) := by
      have sub : S.powersetCard r \ E ⊆ (S ∪ T).powersetCard r \ E := by
        intro e he
        obtain ⟨h,g⟩ := mem_sdiff.mp he
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
          ⟨Subset.trans (mem_powersetCard.mp h).1 subset_union_left,(mem_powersetCard.mp h).2⟩,g⟩
      have le := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)) hK
      rw [form,(sides T ht).1,Nat.add_sub_cancel_left,Nat.cast_add]
      unfold K at le score
      unfold c at score
      by_cases rk : r ≤ k
      · have val : (k : ℝ)*T.card.choose r + 1 ≤ (T.card : ℝ)*k.choose r :=
          by exact_mod_cast num k r T.card hr rk pt htk
        constructor
        · linarith only [val,le,score]
        · intro _; linarith only [val,le,score]
      · rw [Nat.choose_eq_zero_of_lt (by omega : T.card < r),Nat.cast_zero]
        rw [Nat.choose_eq_zero_of_lt (by omega : k < r),Nat.cast_zero] at score ⊢
        exact ⟨by linarith only [le,score],fun t => (rk t).elim⟩
    have cap (T : Finset (Fin n)) (ht : T ⊆ W \ S) (pt : 0 < T.card)
        (lt : k + T.card < W.card) :
        D (S ∪ T) ≤ s ∧ (r ≤ k → 0 < s → D (S ∪ T) + 1 ≤ s ∨ D (S ∪ T) ≤ 0) := by
      rcases lt_or_ge T.card k with h|h
      · obtain ⟨a,b⟩ := small T ht pt h
        exact ⟨a,fun rk _ => Or.inl (b rk)⟩
      by_cases hp : 0 < D (S ∪ T)
      · obtain ⟨cs,sub⟩ := sides T ht
        have step := ih (S ∪ T) ⟨sub,fun rev => by have := card_le_card rev; omega⟩
          (by omega) hp
        have b : D (S ∪ T) + 1 ≤ s := step.2.2 S subset_union_left hsk
        exact ⟨by linarith,fun _ _ => Or.inl b⟩
      · exact ⟨by linarith,fun _ _ => Or.inr (by linarith)⟩
    have join : D W ≤ D (S ∪ A) + D (S ∪ B) - s := by
      have cnt := missed_cross hs hu hd hsep (r := r)
      rw [card_sdiff_of_subset hs,hsk] at cnt
      have le := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr cnt) hK
      push_cast at le
      have mass : (W.card:ℝ)*c = ((k:ℝ)+A.card+B.card)*c := by
        rw [count,Nat.cast_add,Nat.cast_add]
      rw [form,form,form,(sides A ca).1,(sides B cb).1,Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_add]
      unfold K at le score
      unfold c at score mass
      linarith only [mass,le,score]
    have pa := card_pos.mpr ha
    have pb := card_pos.mpr hb
    have la := cap A ca pa (by omega)
    have lb := cap B cb pb (by omega)
    have sa : D W ≤ s := by linarith only [join,la.1,lb.1]
    have sk : s ≤ K*c := by
      linarith only [score,mul_nonneg hK (Nat.cast_nonneg (α := ℝ) (S.powersetCard r \ E).card)]
    have rk : r ≤ k := by
      by_contra! h
      have z : c = 0 := by simp [c,Nat.choose_eq_zero_of_lt h]
      rw [z,mul_zero] at sk
      linarith
    have da : D W + 1 ≤ D (S ∪ A) := by
      rcases lb.2 rk (lt_of_lt_of_le pos sa) with b|b <;> linarith only [join,b,pos,la.1]
    have db : D W + 1 ≤ D (S ∪ B) := by
      rcases la.2 rk (lt_of_lt_of_le pos sa) with a|a <;> linarith only [join,a,pos,lb.1]
    have lift (T : Finset (Fin n)) (ht : T ⊆ W \ S)
        (lt : k + T.card < W.card) (large : 2*k ≤ k + T.card)
        (half : W.card ≤ 2*(k+T.card)) (better : D W + 1 ≤ D (S ∪ T)) :
        ∃ j : ℕ, W.card ≤ 3*k*2^j ∧ D W + j ≤ ((k*k.choose r : ℕ) : ℝ) := by
      obtain ⟨cs,sub⟩ := sides T ht
      obtain ⟨j,hj,b⟩ := (ih (S ∪ T) ⟨sub,fun rev => by have := card_le_card rev; omega⟩
        (by omega) (by linarith)).2.1
      refine ⟨j+1,?_,?_⟩
      · rw [pow_succ,← mul_assoc]
        omega
      · rw [Nat.cast_add,Nat.cast_one]
        linarith only [better,b]
    have budget : ∃ j : ℕ, W.card ≤ 3*k*2^j ∧ D W + j ≤ ((k*k.choose r : ℕ) : ℝ) := by
      by_cases hw3 : W.card ≤ 3*k
      · refine ⟨0,by simpa using hw3,?_⟩
        rw [Nat.cast_zero,add_zero,Nat.cast_mul]
        exact sa.trans sk
      rcases le_total A.card B.card with ab|ab
      · exact lift B cb (by omega) (by omega) (by omega) db
      · exact lift A ca (by omega) (by omega) (by omega) da
    refine ⟨rk,budget,?_⟩
    obtain ⟨j,hj,b⟩ := budget
    have jle : j ≤ k*k.choose r := by
      exact_mod_cast (show (j:ℝ) ≤ ((k*k.choose r : ℕ) : ℝ) by linarith only [b,pos])
    have window := hj.trans (Nat.mul_le_mul_left (3*k)
      (Nat.pow_le_pow_right (by decide : 0 < 2) jle))
    intro T ht ct
    rw [form] at pos ⊢
    exact localBound k r hr rk n E uniform bad W hw window T ht ct pos

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1808_00455.main := by
  intro num loc k r hk hr
  refine ⟨3*k*2^(k*k.choose r)+1,?_⟩
  intro n hn E uniform maximal
  let D := fun W : Finset (Fin n) => (k : ℝ) *
    (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
    ((W.card : ℝ) - 2*k) * k.choose r
  have size : (univ : Finset (Fin n)).card = n := by simp
  have hw : 2*k ≤ (univ : Finset (Fin n)).card := by
    have := Nat.le_mul_of_pos_right (3*k) (by exact Nat.two_pow_pos (k*k.choose r))
    omega
  have nonpos : D univ ≤ 0 := by
    by_contra! h
    obtain ⟨j,hj,b⟩ := (finite_window num loc hk hr uniform maximal.1 D (fun _ => rfl) univ hw h).2.1
    have jle : j ≤ k*k.choose r := by
      exact_mod_cast (show (j:ℝ) ≤ ((k*k.choose r : ℕ) : ℝ) by linarith only [b,h])
    have := hj.trans (Nat.mul_le_mul_left (3*k) (Nat.pow_le_pow_right (by decide : 0 < 2) jle))
    omega
  have cover : E ⊆ (univ : Finset (Fin n)).powersetCard r := fun _ h =>
    mem_powersetCard.mpr ⟨subset_univ _,uniform _ h⟩
  have total := card_sdiff_add_card_eq_card cover
  rw [card_powersetCard,size] at total
  have eq : (((univ : Finset (Fin n)).powersetCard r \ E).card : ℝ) =
      (n.choose r : ℝ) - E.card := by
    apply eq_sub_of_add_eq
    exact_mod_cast total
  unfold D at nonpos
  rw [eq,size] at nonpos
  have kp : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
  have kn : (k:ℝ) ≠ 0 := by linarith
  have cancel : (k:ℝ)*((n:ℝ)/k) = n := mul_div_cancel₀ _ kn
  have fix := congrArg (fun z : ℝ => z*(k.choose r : ℝ)) cancel
  linarith only [nonpos,fix]

end
end OMA.R_arxiv_1808_00455_R1
