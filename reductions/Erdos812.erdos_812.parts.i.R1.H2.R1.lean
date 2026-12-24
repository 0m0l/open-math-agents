import OMAReductions.R_Erdos812_erdos_812_parts_i_R1

/-! # Alteration bound for Ramsey growth -/

-- Reduction Erdos812.erdos_812.parts.i.R1.H2.R1 of step Erdos812.erdos_812.parts.i.R1.H2
-- Credit: @kumagi

namespace OMA.R_Erdos812_erdos_812_parts_i_R1_H2_R1

open Finset
open scoped Classical

/- Two-block alteration for successive diagonal Ramsey numbers

For two n-avoiding graphs of arbitrary orders a and d, a pattern is a pair of homogeneous
sets of the same color and total size n+1. Its weight is the probability
that every cross edge agrees with this color. Thin means the smaller side
has at most a quarter of the vertices.

Write m = R(n)-1. If one pair has weight below a+d-5m/4, an alteration gives an avoiding
graph of order greater than 5m/4. Thus only orders where every pair has
large weight remain. The two hypotheses separate these orders according
to whether thin patterns alone necessarily have weight at least half the threshold.
At a=d=m, the total and thin thresholds are 3m/4 and 3m/8, respectively.
Each asks for a single graph at the critical order plus a fraction of it.
-/

/-- Thin patterns are unavoidable for every pair. -/
def H1 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    let patterns := fun {a d : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)) =>
      univ.filter fun p : Finset (Fin a) × Finset (Fin d) × Bool =>
        p.1.card + p.2.1.card = n+1 ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.1.card ∧
        mono G p.2.2 p.1 ∧ mono H p.2.2 p.2.1
    let w := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => (1 : ℚ) / 2 ^ (p.1.card * p.2.1.card)
    let thin := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => 4 * min p.1.card p.2.1.card ≤ n+1
    (∀ G : SimpleGraph (Fin (m+1)), ¬ avoids n G) →
    (∃ G : SimpleGraph (Fin m), avoids n G) →
    (∀ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G → avoids n H →
      4 * (∑ p ∈ patterns G H, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m) →
    (∀ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G → avoids n H →
      8 * (∑ p ∈ patterns G H with thin p, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m) →
    ∃ F : SimpleGraph (Fin (m + m/k)), avoids (n+1) F

/-- There is a pair with light thin patterns but heavy balanced ones. -/
def H2 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    let patterns := fun {a d : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)) =>
      univ.filter fun p : Finset (Fin a) × Finset (Fin d) × Bool =>
        p.1.card + p.2.1.card = n+1 ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.1.card ∧
        mono G p.2.2 p.1 ∧ mono H p.2.2 p.2.1
    let w := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => (1 : ℚ) / 2 ^ (p.1.card * p.2.1.card)
    let thin := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => 4 * min p.1.card p.2.1.card ≤ n+1
    (∀ G : SimpleGraph (Fin (m+1)), ¬ avoids n G) →
    (∃ G : SimpleGraph (Fin m), avoids n G) →
    (∀ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G → avoids n H →
      4 * (∑ p ∈ patterns G H, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m) →
    (∃ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G ∧ avoids n H ∧
      8 * (∑ p ∈ patterns G H with thin p, w p) < 4 * ((a : ℚ) + d) - 5 * m ∧
      8 * (∑ p ∈ patterns G H with ¬ thin p, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m) →
    ∃ F : SimpleGraph (Fin (m + m/k)), avoids (n+1) F

/-- Exact number of completions of a prescribed Boolean rectangle. -/
lemma cube {E : Type} [Fintype E] (R : Finset E) (b : Bool) :
    ((univ.filter fun f : E → Bool => ∀ e ∈ R, f e = b).card : ℚ) =
      (Fintype.card (E → Bool) : ℚ) * (1 / 2 ^ R.card) := by
  let D (e : E) : Finset Bool := if e ∈ R then {b} else univ
  have eq : (univ.filter fun f : E → Bool => ∀ e ∈ R, f e = b) = Fintype.piFinset D := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h e
      by_cases a : e ∈ R <;> simp [D, a, h]
    · intro h e he
      simpa [D, he] using h e
  have hc (e : E) : (D e).card = if e ∈ R then 1 else 2 := by
    by_cases h : e ∈ R <;> simp [D, h]
  rw [eq, Fintype.card_piFinset]
  simp_rw [hc]
  rw [prod_ite (fun _ => (1 : ℕ)) (fun _ => 2)]
  simp only [prod_const_one, one_mul, prod_const, Fintype.card_fun, Fintype.card_bool]
  have h := card_filter_add_card_filter_not (s := univ) (fun e => e ∈ R)
  simp only [filter_mem_eq_inter, univ_inter, card_univ] at h
  push_cast
  rw [← h, pow_add, mul_one_div, mul_comm _ ((2 : ℚ) ^ _), mul_div_cancel_right₀ _ (by positivity)]

/-- Average over all cross matrices, without any independence between patterns. -/
lemma average {E P : Type} [Fintype E] (D : Finset P) (R : P → Finset E) (b : P → Bool) :
    ∃ f : E → Bool, ((D.filter fun p => ∀ e ∈ R p, f e = b p).card : ℚ) ≤
      ∑ p ∈ D, (1 : ℚ) / 2 ^ (R p).card := by
  let hit (f : E → Bool) (p : P) := ∀ e ∈ R p, f e = b p
  have eq : (∑ f : E → Bool, ((D.filter (hit f)).card : ℚ)) =
      ∑ _f : E → Bool, ∑ p ∈ D, (1 : ℚ) / 2 ^ (R p).card := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    conv_rhs => rw [sum_const, card_univ, nsmul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [sum_boole (fun f => hit f p)]
    exact cube (R p) (b p)
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty eq.le
  exact ⟨f, hf⟩

lemma sides {V : Type} {n : ℕ} (G : SimpleGraph V) (S : Finset V) (b : Bool) :
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    avoids n G → mono G b S → S.card < n := by
  intro mono avoids h hs
  by_contra! hge
  obtain ⟨T,ht,e⟩ := exists_subset_card_eq hge
  exact h T e b fun u hu v hv => hs u (ht hu) v (ht hv)

/-- The deterministic alteration, including the loss of at most one vertex per
bad pattern. The retained graph contains the whole right block. -/
lemma alter {n a d : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)) :
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    let patterns := fun (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)) =>
      univ.filter fun p : Finset (Fin a) × Finset (Fin d) × Bool =>
        p.1.card + p.2.1.card = n+1 ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.1.card ∧
        mono G p.2.2 p.1 ∧ mono H p.2.2 p.2.1
    let w := fun p : Finset (Fin a) × Finset (Fin d) × Bool => (1 : ℚ) / 2 ^ (p.1.card * p.2.1.card)
    avoids n G → avoids n H →
    ∃ (U : Finset (Fin a ⊕ Fin d)) (J : SimpleGraph (Fin a ⊕ Fin d)),
      (a : ℚ) + d ≤ U.card + ∑ p ∈ patterns G H, w p ∧
      (∀ v, Sum.inr v ∈ U) ∧
      ∀ S : Finset (Fin a ⊕ Fin d), S ⊆ U → S.card = n+1 → ∀ b, ¬mono J b S := by
  intro mono avoids patterns w hg hh
  let D := patterns G H
  let R (p : Finset (Fin a) × Finset (Fin d) × Bool) := p.1 ×ˢ p.2.1
  obtain ⟨f, hcost⟩ := average D R (fun p => p.2.2)
  let B := D.filter fun p => ∀ e ∈ R p, f e = p.2.2
  have cost : (B.card : ℚ) ≤ ∑ p ∈ D, w p := by
    simpa only [B, R, card_product, w] using hcost
  have chooseLeft (p : ↥B) : ∃ x, x ∈ p.val.1 := by
    have h2 := (mem_filter.mp (mem_filter.mp p.property).1).2.2.1
    exact card_pos.mp (by omega)
  choose left hleft using chooseLeft
  let X : Finset (Fin a ⊕ Fin d) := univ.image fun p : ↥B => Sum.inl (left p)
  let U := univ \ X
  let adj : Fin a ⊕ Fin d → Fin a ⊕ Fin d → Prop
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | .inl x, .inr y => f (x,y) = true
    | .inr y, .inl x => f (x,y) = true
  let J : SimpleGraph (Fin a ⊕ Fin d) := {
    Adj := adj
    symm := ⟨by
      intro a b
      cases a <;> cases b <;> simp only [adj]
      · exact fun h => h.symm
      · exact id
      · exact id
      · exact fun h => h.symm⟩
    loopless := ⟨by intro x; cases x <;> simp [adj]⟩ }
  refine ⟨U,J,?_,?_,?_⟩
  · have hx : X.card ≤ B.card := card_image_le.trans (by simp)
    have he : U.card + X.card = a + d := by
      simpa [U, Fintype.card_sum] using card_sdiff_add_card_inter univ X
    have he' : (a : ℚ) + d ≤ U.card + (B.card : ℚ) := by
      exact_mod_cast (show a+d ≤ U.card + B.card by omega)
    exact he'.trans (add_le_add_right cost _)
  · intro v
    simp [U,X]
  intro S sub sz b hs
  have l : mono G b S.toLeft := by
    intro x hx y hy ne
    exact hs _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (by simpa)
  have r : mono H b S.toRight := by
    intro x hx y hy ne
    exact hs _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (by simpa)
  have ls := sides G S.toLeft b hg l
  have rs := sides H S.toRight b hh r
  have sum : S.toLeft.card + S.toRight.card = n+1 := card_toLeft_add_card_toRight.trans sz
  let p : Finset (Fin a) × Finset (Fin d) × Bool := (S.toLeft,S.toRight,b)
  have hp : p ∈ B := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sum,by dsimp [p]; omega,
      by dsimp [p]; omega,l,r⟩,?_⟩
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have eq : f (x,y) = true ↔ b = true :=
      hs _ (mem_toLeft.mp hx) _ (mem_toRight.mp hy) (by simp)
    exact Bool.eq_iff_iff.mpr eq
  let t : ↥B := ⟨p,hp⟩
  have inS : Sum.inl (left t) ∈ S := mem_toLeft.mp (hleft t)
  exact (mem_sdiff.mp (sub inS)).2 (mem_image.mpr ⟨t,mem_univ _,rfl⟩)

lemma restrict {V : Type} (J : SimpleGraph V) (U : Finset V) {t M : ℕ} (hm : M ≤ U.card) :
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    (∀ S : Finset V, S ⊆ U → S.card = t → ∀ b, ¬ mono J b S) →
      ∃ F : SimpleGraph (Fin M), avoids t F := by
  intro mono avoids hu
  let e : Fin M ↪ V := (Fin.castLEEmb hm).trans
    (U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨J.comap e, ?_⟩
  intro S sz b h
  apply hu (S.map e) _ (by simpa) b
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact h i hi j hj (fun eq => ne (congrArg e eq))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (U.equivFin.symm (Fin.castLEEmb hm i)).property

lemma critical {n : ℕ} (hn : 2 ≤ n) :
    let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
    let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
    ∃ m : ℕ, n ≤ m+1 ∧ (∀ G : SimpleGraph (Fin (m+1)), ¬ avoids n G) ∧
      ∃ G : SimpleGraph (Fin m), avoids n G := by
  intro mono avoids
  let P (m : ℕ) := ∀ G : SimpleGraph (Fin m), ¬ avoids n G
  have ex : ∃ m, P m := by
    refine ⟨(n+n).choose n, ?_⟩
    intro G h
    let c (S : Finset (Fin ((n+n).choose n))) :=
      decide (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    obtain ⟨S, _, sz, hs⟩ | ⟨S, _, sz, hs⟩ :=
      Combinatorics.Diagonal.hasRamseyProperty_choose n n c univ (by simp)
    · apply h S sz false
      intro u hu v hv ne
      simp only [Bool.false_eq_true, iff_false]
      intro a
      have f := hs {u,v} (insert_subset hu (singleton_subset_iff.mpr hv)) (by simp [ne])
      have yes : c {u,v} = true := by
        apply decide_eq_true
        intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · contradiction
        · exact a
        · exact a.symm
        · contradiction
      simp [f] at yes
    · apply h S sz true
      intro u hu v hv ne
      have f := hs {u,v} (insert_subset hu (singleton_subset_iff.mpr hv)) (by simp [ne])
      exact ⟨fun _ => rfl, fun _ => of_decide_eq_true f u (by simp) v (by simp) ne⟩
  have good := Nat.find_spec ex
  have lb : n ≤ Nat.find ex := by
    by_contra! lt
    apply good ⊥
    intro S sz
    have hc := card_le_univ S
    rw [Fintype.card_fin] at hc
    omega
  let m := Nat.find ex - 1
  have me : m + 1 = Nat.find ex := by unfold m; omega
  have no : ¬P m := Nat.find_min ex (by omega)
  unfold P at no
  push Not at no
  exact ⟨m, by omega, show P (m+1) by rwa [me], no⟩

lemma room {M m k i : ℕ} (h : 2*k*M < (2*k+1)*(m+1)) (hm : 2*k ≤ m)
    (hi : 1 ≤ i) (hle : i ≤ k) : M ≤ m + m/i := by
  suffices g : M - m ≤ m/i by omega
  rw [Nat.le_div_iff_mul_le hi]
  apply le_trans (Nat.mul_le_mul_left _ hle)
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos812_erdos_812_parts_i_R1.H2 := by
  rintro ⟨i,Ni,hi,one⟩ ⟨j,Nj,hj,two⟩
  let k := max 4 (max i j)
  have hk : 4 ≤ k := le_max_left _ _
  have ik : i ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have jk : j ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨2*k, max (2*k+1) (max Ni Nj), by omega, ?_⟩
  intro n hn
  let mono := fun {V : Type} (G : SimpleGraph V) (b : Bool) (S : Finset V) =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ b = true)
  let avoids := fun {V : Type} (t : ℕ) (G : SimpleGraph V) =>
      ∀ S : Finset V, S.card = t → ∀ b, ¬ mono G b S
  obtain ⟨m,lb,force,crit⟩ := critical (n := n) (by omega)
  have hm : 2*k ≤ m := by omega
  refine ⟨m+1, ?_, ?_⟩
  · intro G
    by_contra! no
    apply force G
    intro S sz b hs
    obtain ⟨a,c⟩ := no S sz
    cases b
    · obtain ⟨u,hu,v,hv,ne,e⟩ := c
      exact Bool.false_ne_true ((hs u hu v hv ne).mp e)
    · obtain ⟨u,hu,v,hv,ne,e⟩ := a
      exact e ((hs u hu v hv ne).mpr rfl)
  intro M hM
  let patterns := fun {a d : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)) =>
      univ.filter fun p : Finset (Fin a) × Finset (Fin d) × Bool =>
        p.1.card + p.2.1.card = n+1 ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.1.card ∧
        mono G p.2.2 p.1 ∧ mono H p.2.2 p.2.1
  let w := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => (1 : ℚ) / 2 ^ (p.1.card * p.2.1.card)
  let thin := fun {a d : ℕ} (p : Finset (Fin a) × Finset (Fin d) × Bool) => 4 * min p.1.card p.2.1.card ≤ n+1
  suffices witness : ∃ F : SimpleGraph (Fin M), avoids (n+1) F by
    obtain ⟨F,hF⟩ := witness
    refine ⟨F, ?_⟩
    intro T sz
    constructor
    · by_contra! h
      exact hF T sz true fun u hu v hv ne => ⟨fun _ => rfl,fun _ => h u hu v hv ne⟩
    · by_contra! h
      exact hF T sz false fun u hu v hv ne =>
        ⟨fun a => (h u hu v hv ne a).elim, fun e => (Bool.false_ne_true e).elim⟩
  have down {q : ℕ} (le : M ≤ q) (ex : ∃ F : SimpleGraph (Fin q), avoids (n+1) F) :
      ∃ F : SimpleGraph (Fin M), avoids (n+1) F := by
    obtain ⟨F,hF⟩ := ex
    exact restrict F univ (by simpa using le) (fun S _ => hF S)
  by_cases heavy : ∀ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G → avoids n H →
      4 * (∑ p ∈ patterns G H, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m
  · by_cases h : ∀ (a d : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin d)), avoids n G → avoids n H →
        8 * (∑ p ∈ patterns G H with thin p, w p) ≥ 4 * ((a : ℚ) + d) - 5 * m
    · exact down (room hM hm hi ik) (one n (by omega) m force crit heavy h)
    · push Not at h
      obtain ⟨a,d,G,H,hg,hh,low⟩ := h
      apply down (room hM hm hj jk)
      apply two n (by omega) m force crit heavy
      refine ⟨a,d,G,H,hg,hh,low,?_⟩
      have total := heavy a d G H hg hh
      rw [← sum_filter_add_sum_filter_not (patterns G H) thin w] at total
      linarith
  · push Not at heavy
    obtain ⟨a,d,G,H,hg,hh,low⟩ := heavy
    obtain ⟨U,J,hu,_,good⟩ := alter G H hg hh
    have big : 5*m ≤ 4*U.card := by
      have claim : (5 : ℚ)*m ≤ 4*U.card := by
        change (a : ℚ) + d ≤ U.card + ∑ p ∈ patterns G H, w p at hu
        linarith
      exact_mod_cast claim
    have small := room hM hm (show 1 ≤ 4 by omega) hk
    exact restrict J U (by omega) good

end OMA.R_Erdos812_erdos_812_parts_i_R1_H2_R1
