import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1
import Mathlib.Combinatorics.Hall.Finite

-- Credit: @qtyan0721. AI-assisted with OpenAI Codex.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/324634
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.lean
-- See also the proposed sparse regime in PR #324402.

/- A forbidden-entry argument for Brandt's lower bound.
For 12n ≤ D² and 120D ≤ n the embedding is unconditional if the red
maximum degree is at most D and there is a blue clique of size D.
H1 isolates the classical triangle-free Ramsey input at smaller degrees.
H2 only concerns hosts with a vertex of linear red degree. -/
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3
open Finset SimpleGraph
open scoped Classical
variable {W V : Type} [Fintype W] [Fintype V]

omit [Fintype V] in
lemma zero_in {S : Finset V} (w : V → ℕ) (h : ∑ b ∈ S, w b < S.card) :
    ∃ b ∈ S, w b = 0 := by
  by_contra! bad
  have := Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := w)
    (fun b hb => Nat.one_le_iff_ne_zero.mpr (bad b hb))
  simp at this
  omega

omit [Fintype V] in
lemma complete_inside (U : Finset W) (S : Finset V) (F : W → V → ℕ)
    (size : U.card = S.card) (row : ∀ a ∈ U, 2*(∑ b ∈ S, F a b) < S.card)
    (col : ∀ b ∈ S, 2*(∑ a ∈ U, F a b) < S.card) :
    ∃ f : ↥U → V, Function.Injective f ∧ ∀ a, f a ∈ S ∧ F a (f a) = 0 := by
  let T (a : ↥U) := S.filter fun b => F a b = 0
  have hall : ∀ A : Finset ↥U, A.card ≤ (A.biUnion T).card := by
    intro A
    by_cases small : 2*A.card ≤ S.card
    · by_cases emp : A = ∅
      · simp [emp]
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
      have l := Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := fun b =>
          (if F a b = 0 then 1 else 0) + F a b) (by intro b _; split <;> omega)
      rw [sum_add_distrib, sum_boole] at l
      simp only [sum_const,smul_eq_mul,mul_one] at l
      have j : (T a).card ≤ (A.biUnion T).card := card_le_card (subset_biUnion_of_mem T ha)
      change (S.filter (fun b => F a b = 0)).card ≤ (A.biUnion T).card at j
      simp only [Nat.cast_id] at l
      have := row _ a.property
      omega
    have sub : S ⊆ A.biUnion T := by
      intro b hb
      by_contra bad
      have g (a : ↥U) (ha : a ∈ A) : 1 ≤ F a b := by
        apply Nat.one_le_iff_ne_zero.mpr
        exact fun z => bad (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb,z⟩⟩)
      have l : A.card ≤ ∑ a ∈ U, F a b := calc
        _ = ∑ _a ∈ A, 1 := by simp
        _ ≤ ∑ a ∈ A, F a b := sum_le_sum g
        _ = ∑ a ∈ A.image Subtype.val, F a b :=
          (sum_image (f := fun a => F a b) Subtype.val_injective.injOn).symm
        _ ≤ _ := sum_le_sum_of_subset (by
          intro a ha; obtain ⟨u,_,rfl⟩ := mem_image.mp ha; exact u.property)
      have := col _ hb
      omega
    have := card_le_univ A
    rw [Fintype.card_coe] at this
    exact (this.trans_eq size).trans (card_le_card sub)
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨f,hi,fun a => mem_filter.mp (hf a)⟩

omit [Fintype W] in
lemma pick_cost {U : Finset W} (w : W → ℕ) {k : ℕ}
    (hu : 0 < U.card) (h : ∑ a ∈ U, w a ≤ U.card*k) : ∃ a ∈ U, w a ≤ k := by
  by_contra! bad
  have := sum_lt_sum_of_nonempty (card_pos.mp hu) bad
  simp only [sum_const,smul_eq_mul] at this
  omega

lemma cross_sum (S : Finset V) (C : SimpleGraph V) (D : ℕ)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D) :
    ∑ y : V, (S ∩ C.neighborFinset y).card ≤ S.card*D := by
  have eq (y : V) : (S ∩ C.neighborFinset y).card =
      ∑ b ∈ S, if y ∈ C.neighborFinset b then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext b
    simp [adj_comm]
  simp_rw [eq]
  rw [sum_comm]
  refine le_trans (b := ∑ _b ∈ S, D) (sum_le_sum fun b _ => ?_) (by simp)
  rw [sum_boole]
  exact (card_le_card (show univ.filter (fun y => y ∈ C.neighborFinset b) ⊆
    C.neighborFinset b by exact fun a ha => (mem_filter.mp ha).2)).trans (deg b)

lemma get_outside (C : SimpleGraph V) (S : Finset V) (v : V → ℕ)
    {n D d : ℕ} (size : Fintype.card V = 2*n-1) (big : 120*D ≤ n)
    (scale : 12*n ≤ D*D) (dp : 0 < D) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cost : (∑ y, v y) + D*d ≤ 3*n) (low : 2*n ≤ 2*D + D*d) :
    ∃ y, y ∉ S ∧ v y = 0 ∧ 4*d ≤ D ∧ 4*(S ∩ C.neighborFinset y).card ≤ D ∧
      d*(S ∩ C.neighborFinset y).card ≤ 6*D := by
  let B := univ.filter fun y => v y ≠ 0
  have hb : B.card ≤ ∑ y, v y := by
    unfold B
    have h := sum_le_sum (s := univ) (f := fun y => if v y ≠ 0 then 1 else 0) (g := v) (by intro y _; split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using h
  let Y := (S ∪ B)ᶜ
  have room : n ≤ 2*Y.card := by
    dsimp [Y]
    rw [card_compl, size]
    have := card_union_le S B
    omega
  have av : ∑ y ∈ Y, n * (S ∩ C.neighborFinset y).card ≤ Y.card * (2*(D*D)) := by
    rw [← mul_sum]
    have sm := (sum_le_sum_of_subset (f := fun y => (S ∩ C.neighborFinset y).card)
      (subset_univ Y)).trans (cross_sum S C D deg)
    calc
      _ ≤ n*(D*D) := Nat.mul_le_mul_left _ (sm.trans (Nat.mul_le_mul_right D cap))
      _ ≤ (2*Y.card)*(D*D) := Nat.mul_le_mul_right _ room
      _ = _ := by ring
  obtain ⟨y,hy,l⟩ := pick_cost _ (by omega) av
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hy))
  have z : v y = 0 := by simpa [B] using b
  refine ⟨y,a,z,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ dp
    nlinarith
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith [Nat.mul_le_mul_right D big]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n*D from Nat.mul_pos (by omega) dp)
    calc
      _ = (D*d) * (n*(S ∩ C.neighborFinset y).card) := by ring
      _ ≤ (3*n)*(2*(D*D)) := Nat.mul_le_mul (by omega) l
      _ = _ := by ring

omit [Fintype W] [Fintype V] in
lemma inc_cost (U : Finset W) (S : Finset V) (A : Finset W) (B : Finset V)
    (F : W → V → ℕ) :
    (∑ a ∈ U, ∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) ≤
      (∑ a ∈ U, ∑ b ∈ S, F a b) + A.card * (S ∩ B).card := by
  have eq (a : W) : (∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) =
      (∑ b ∈ S, F a b) + if a ∈ A then (S ∩ B).card else 0 := by
    by_cases ha : a ∈ A
    · simp only [ha,true_and,if_true,sum_add_distrib,sum_boole]
      congr 2
    simp [ha]
  simp_rw [eq]
  rw [sum_add_distrib]
  apply Nat.add_le_add_left
  rw [← sum_filter, sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (fun a ha => (mem_filter.mp ha).2))

omit [Fintype W] [Fintype V] in
lemma inc_line (S : Finset V) (A : Finset W) (B : Finset V) (F : W → V → ℕ)
    (a : W) :
    (∑ b ∈ S, (F a b + if a ∈ A ∧ b ∈ B then 1 else 0)) ≤
      (∑ b ∈ S, F a b) + (S ∩ B).card := by
  rw [sum_add_distrib, sum_boole]
  exact Nat.add_le_add_left (card_le_card (by
    intro v h
    obtain ⟨a,_,b⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨a,b⟩)) _

lemma cost_all (U : Finset W) (F : W → V → ℕ) (A : Finset W) (B : Finset V)
    (x : W) (y : V) (D : ℕ) (hb : B.card ≤ D) (hx : x ∈ U)
    (J : SimpleGraph W) (ha : A.card = J.degree x) :
    (∑ a ∈ U.erase x, ((∑ b, (F a b + (if a ∈ A ∧ b ∈ B then 1 else 0) +
        if b = y then 1 else 0)) + D*J.degree a + Fintype.card W)) ≤
    ∑ a ∈ U, ((∑ b, F a b) + D*J.degree a + Fintype.card W) := by
  let T := U.erase x
  have hcost := inc_cost T univ A B F
  rw [univ_inter] at hcost
  simp only [sum_add_distrib] at hcost
  have hbound : A.card*B.card ≤ D*J.degree x := by rw [ha,mul_comm]; exact Nat.mul_le_mul_right _ hb
  have hu := card_le_univ T
  rw [← sum_erase_add _ _ hx]
  change (∑ a ∈ T, _) ≤ (∑ a ∈ T, _) + _
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,smul_eq_mul,mul_one]
  omega

omit [Fintype W] [Fintype V] in
lemma pay (F : W → V → ℕ) (U : Finset W) (S : Finset V) (x : W) (y : V) (D : ℕ)
    (hx : x ∈ U) (hy : y ∈ S)
    (high : D ≤ 3*(∑ b ∈ S, F x b) ∨ D ≤ 3*(∑ a ∈ U, F a y)) :
    3*(∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) + D ≤
      3*(∑ a ∈ U, ∑ b ∈ S, F a b) := by
  rcases high with r | c
  · have h : (∑ a ∈ U.erase x, ∑ b ∈ S.erase y, F a b) ≤ ∑ a ∈ U.erase x, ∑ b ∈ S, F a b :=
      sum_le_sum fun a _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add U (fun a => ∑ b ∈ S, F a b) hx]
    omega
  · rw [sum_comm, sum_comm (s := U)]
    have h : (∑ b ∈ S.erase y, ∑ a ∈ U.erase x, F a b) ≤ ∑ b ∈ S.erase y, ∑ a ∈ U, F a b :=
      sum_le_sum fun b _ => sum_le_sum_of_subset (erase_subset _ _)
    rw [← sum_erase_add S (fun b => ∑ a ∈ U, F a b) hy]
    omega

/-- Choose a permissible placement. The second alternative spends
one of the k outside positions and controls both marginal increments. -/
lemma choose_cell (J : SimpleGraph W) (C : SimpleGraph V) (U : Finset W)
    (S : Finset V) (F : W → V → ℕ) {n D : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 120*D ≤ n)
    (scale : 12*n ≤ D*D) (dp : 0 < D) (cap : S.card ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 2*n ≤ 2*D + D*J.degree x)
    (total : (∑ a ∈ U, ((∑ b, F a b) + D*J.degree a + Fintype.card W)) ≤ D*(2*n+10*D))
    (wide : 7*D ≤ 10*S.card) (le : S.card ≤ U.card)
    (row : ∀ a ∈ U, 3*(∑ b ∈ S, F a b) ≤ 2*D)
    (col : ∀ b ∈ S, 3*(∑ a ∈ U, F a b) ≤ 2*D)
    (unfinished : ¬ (U.card = S.card ∧ (∀ a ∈ U, 3*(∑ b ∈ S, F a b) < D) ∧
      (∀ b ∈ S, 3*(∑ a ∈ U, F a b) < D))) :
    ∃ x ∈ U, ∃ y, F x y = 0 ∧
      ((y ∈ S ∧ (D ≤ 3*(∑ b ∈ S, F x b) ∨ D ≤ 3*(∑ a ∈ U, F a y))) ∨
       (y ∉ S ∧ S.card < U.card ∧ (∀ a ∈ U, 3*(∑ b ∈ S, F a b) < D) ∧
       (∀ b ∈ S, 3*(∑ a ∈ U, F a b) < D) ∧ 4*J.degree x ≤ D ∧
       4*(S ∩ C.neighborFinset y).card ≤ D ∧ J.degree x*(S ∩ C.neighborFinset y).card ≤ 6*D)) := by
  by_cases r : ∀ a ∈ U, 3*(∑ b ∈ S, F a b) < D
  · by_cases c : ∀ b ∈ S, 3*(∑ a ∈ U, F a b) < D
    · have lt : S.card < U.card := lt_of_le_of_ne le fun eq => unfinished ⟨eq.symm,r,c⟩
      have av : D*(2*n+10*D) ≤ U.card*(3*n) := by
        nlinarith [Nat.mul_le_mul_left D big, Nat.mul_le_mul_right n
          (show 7*D ≤ 10*U.card by omega)]
      obtain ⟨x,hx,small⟩ := pick_cost _ (by omega) (total.trans av)
      obtain ⟨y,hy,z,p,q,f⟩ := get_outside C S (F x) size big scale dp cap deg
        (by exact le_trans (Nat.le_add_right _ _) small) (low x)
      exact ⟨x,hx,y,z,.inr ⟨hy,lt,r,c,p,q,f⟩⟩
    push Not at c
    obtain ⟨y,hy,l⟩ := c
    obtain ⟨x,hx,z⟩ := zero_in (S := U) (fun a => F a y) (by have := col _ hy; omega)
    exact ⟨x,hx,y,z,.inl ⟨hy,.inr l⟩⟩
  push Not at r
  obtain ⟨x,hx,l⟩ := r
  obtain ⟨y,hy,z⟩ := zero_in (S := S) (F x) (by have := row _ hx; omega)
  exact ⟨x,hx,y,z,.inl ⟨hy,.inl l⟩⟩

/-- U and S are the unused guest vertices and unused clique positions.
F counts obstructions to a placement. We can freeze a row or column
that costs at least D/3. In the absence of such a line, we either finish
by Hall or place a new guest outside S, adding at most 6D to the matrix.
The mass inequality pays for every frozen line. -/
lemma reservoir (J : SimpleGraph W) (C : SimpleGraph V) {n D k : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 120*D ≤ n)
    (scale : 12*n ≤ D*D) (dp : 0 < D) (gap : 60*k ≤ D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (low : ∀ x, 2*n ≤ 2*D + D*J.degree x)
    (m : ℕ) (U : Finset W) (S : Finset V) (F : W → V → ℕ) (t : ℕ)
    (hu : U.card = m) (le : S.card ≤ U.card) (cap : S.card ≤ D)
    (bal : U.card + t = S.card + k)
    (cl : ∀ b ∈ S, ∀ c ∈ S, ¬ C.Adj b c)
    (mass : 3*(∑ a ∈ U, ∑ b ∈ S, F a b) + (D-S.card)*D ≤ 18*t*D)
    (total : (∑ a ∈ U, ((∑ b, F a b) + D*J.degree a + Fintype.card W)) ≤ D*(2*n+10*D))
    (row : ∀ a ∈ U, 3*(∑ b ∈ S, F a b) ≤ 2*D)
    (col : ∀ b ∈ S, 3*(∑ a ∈ U, F a b) ≤ 2*D) :
    ∃ f : W → V, (∀ a ∈ U, F a (f a) = 0) ∧ Set.InjOn f (↑U) ∧
      ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → ¬ C.Adj (f a) (f b) := by
  induction m using Nat.strong_induction_on generalizing U S F t with
  | _ m ih =>
    have wide : 7*D ≤ 10*S.card := by
      have h : D - S.card ≤ 18*t := Nat.le_of_mul_le_mul_right (by omega) dp
      omega
    by_cases endgame : U.card = S.card ∧ (∀ a ∈ U, 3*(∑ b ∈ S, F a b) < D) ∧
      (∀ b ∈ S, 3*(∑ a ∈ U, F a b) < D)
    · obtain ⟨sz,r,c⟩ := endgame
      obtain ⟨g,gi,gok⟩ := complete_inside U S F sz
        (fun a ha => by have := r a ha; omega) (fun b hb => by have := c b hb; omega)
      obtain ⟨v,_⟩ := card_pos.mp (show S.card > 0 by omega)
      let f (a : W) := if h : a ∈ U then g ⟨a,h⟩ else v
      have ok (a : W) (h : a ∈ U) : f a ∈ S ∧ F a (f a) = 0 := by
        simp only [f,dif_pos h]
        exact gok ⟨a,h⟩
      refine ⟨f,fun a ha => (ok a ha).2,?_, fun a ha b hb _ => cl _ (ok a ha).1 _ (ok b hb).1⟩
      intro a ha b hb eq
      change a ∈ U at ha
      change b ∈ U at hb
      simp only [f,dif_pos ha,dif_pos hb] at eq
      exact congrArg Subtype.val (gi eq)
    obtain ⟨x,hx,y,z,hcase⟩ := choose_cell J C U S F size big scale dp cap deg low
      total wide le row col endgame
    let A := J.neighborFinset x
    let B := C.neighborFinset y
    let G (a : W) (b : V) := F a b + (if a ∈ A ∧ b ∈ B then 1 else 0)
    let H (a : W) (b : V) := G a b + if b = y then 1 else 0
    let T := U.erase x
    let R := S.erase y
    let u := if y ∈ S then t else t+1
    have sub : T ⊆ U := erase_subset _ _
    have sr : R ⊆ S := erase_subset _ _
    have aeq : A.card = J.degree x := card_neighborFinset_eq_degree _ _
    have cnt : T.card + 1 = U.card := card_erase_add_one hx
    have sz : R.card ≤ T.card ∧ T.card + u = R.card+k := by
      dsimp [R,u]
      rcases hcase with h|h
      · rw [card_erase_of_mem h.1,if_pos h.1]; omega
      · rw [erase_eq_of_notMem h.1,if_neg h.1]; omega
    have small : R.card ≤ D := (card_le_card sr).trans cap
    have tot := (cost_all U F A B x y D (deg _) hx J aeq).trans total
    have split (b) (hb : b ∈ R) (a) : H a b = G a b := by
      simp [H,(mem_erase.mp hb).1]
    have upd : 3*(∑ a ∈ T, ∑ b ∈ R, H a b) + (D-R.card)*D ≤ 18*u*D ∧
        (∀ a ∈ T, 3*(∑ b ∈ R, H a b) ≤ 2*D) ∧
        (∀ b ∈ R, 3*(∑ a ∈ T, H a b) ≤ 2*D) := by
      rcases hcase with h|h
      · obtain ⟨hy,high⟩ := h
        have eq (a) (b) (hb : b ∈ R) : H a b = F a b := by
          rw [split b hb]
          have nb : b ∉ B := fun hb' => cl _ hy _ (sr hb) ((mem_neighborFinset C _ _).mp hb')
          simp [G,nb]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ R, H a b) = ∑ a ∈ T, ∑ b ∈ R, F a b :=
            sum_congr rfl fun a _ => sum_congr rfl (eq a)
          rw [he, show u = t by simp [u,hy]]
          have pp := pay F U S x y D hx hy high
          have hh : (D-R.card)*D = (D-S.card)*D + D := by
            rw [show D-R.card = D-S.card+1 by
              have : R.card + 1 = S.card := card_erase_add_one hy
              omega,add_mul,one_mul]
          rw [hh]
          change 3*(∑ a ∈ T, ∑ b ∈ R, F a b) + D ≤ _ at pp
          omega
        · intro a ha
          rw [sum_congr rfl (eq a)]
          exact (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset sr)).trans (row _ (sub ha))
        · intro b hb
          rw [sum_congr rfl (fun a _ => eq a b hb)]
          exact (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset sub)).trans (col _ (sr hb))
      · obtain ⟨hy,_,r,c,da,db,prod⟩ := h
        have rs : R = S := erase_eq_of_notMem hy
        have hG (b) (hb : b ∈ S) (a) : H a b = G a b := split b (rs.symm ▸ hb) a
        have da' : 4*A.card ≤ D := aeq.symm ▸ da
        change 4*(S ∩ B).card ≤ D at db
        rw [rs]
        refine ⟨?_,?_,?_⟩
        · have he : (∑ a ∈ T, ∑ b ∈ S, H a b) = ∑ a ∈ T, ∑ b ∈ S, G a b :=
            sum_congr rfl fun a _ => sum_congr rfl fun b hb => hG _ hb a
          rw [he, show u = t+1 by simp [u,hy],mul_add,mul_one,add_mul]
          have ii : (∑ a ∈ T, ∑ b ∈ S, G a b) ≤ (∑ a ∈ U, ∑ b ∈ S, F a b) + 6*D :=
            (inc_cost T S A B F).trans (Nat.add_le_add (sum_le_sum_of_subset sub)
              (by rw [aeq]; exact prod))
          omega
        · intro a ha
          rw [sum_congr rfl (fun b hb => hG b hb a)]
          have ii : S.sum (G a) ≤ (∑ b ∈ S, F a b) + (S ∩ B).card := inc_line S A B F a
          have := r a (sub ha)
          omega
        · intro b hb
          rw [sum_congr rfl (fun a _ => hG b hb a)]
          have ii : (∑ a ∈ T, G a b) ≤ (∑ a ∈ U, F a b) + A.card := by
            dsimp [G]
            rw [sum_add_distrib,sum_boole]
            exact Nat.add_le_add (sum_le_sum_of_subset sub) (card_le_card fun a ha =>
              (mem_filter.mp ha).2.1)
          have := c b hb
          omega
    obtain ⟨f,hf,fi,fb⟩ := ih T.card (by omega) T R H u rfl sz.1 small sz.2
      (fun _ ha _ hb => cl _ (sr ha) _ (sr hb)) upd.1 tot upd.2.1 upd.2.2
    let g (a) := if a = x then y else f a
    have rest (a) (ha : a ∈ T) :
        F a (g a) = 0 ∧ g a ≠ y ∧ (J.Adj x a → ¬ C.Adj y (g a)) := by
      have hg : g a = f a := if_neg (mem_erase.mp ha).1
      rw [hg]
      have hz := hf a ha
      simp only [H,G,A,B,mem_neighborFinset] at hz
      split_ifs at hz; grind
    refine ⟨g,?_,?_,?_⟩
    · intro a ha
      by_cases e : a = x
      · simpa [g,e] using z
      exact (rest _ (mem_erase.mpr ⟨e,ha⟩)).1
    · intro a ha b hb eq
      by_cases ax : a = x
      · by_contra ne
        subst a
        exact (rest b (mem_erase.mpr ⟨Ne.symm ne,hb⟩)).2.1 (eq.symm.trans (if_pos rfl))
      by_cases bx : b = x
      · subst b
        exact ((rest a (mem_erase.mpr ⟨ax,ha⟩)).2.1 (eq.trans (if_pos rfl))).elim
      exact fi (show a ∈ T from mem_erase.mpr ⟨ax,ha⟩) (show b ∈ T from mem_erase.mpr ⟨bx,hb⟩)
        (by simpa [g,ax,bx] using eq)
    intro a ha b hb e
    by_cases ax : a = x
    · subst a
      rw [show g x = y from if_pos rfl]
      exact (rest b (mem_erase.mpr ⟨e.ne.symm,hb⟩)).2.2 e
    by_cases bx : b = x
    · subst b
      rw [show g x = y from if_pos rfl]
      exact fun h => (rest a (mem_erase.mpr ⟨e.ne,ha⟩)).2.2 e.symm h.symm
    simpa only [g, if_neg ax, if_neg bx] using
      fb _ (mem_erase.mpr ⟨ax,ha⟩) _ (mem_erase.mpr ⟨bx,hb⟩) e

/-- A minimal obstruction is only slightly larger than the clique. -/
lemma short_gap {n s D : ℕ} (big : 120*D ≤ n) (dp : 0 < D) (scale : 12*n ≤ D*D)
    (le : s ≤ n) (ds : D ≤ s) (tight : 2*n*s ≤ s*s + D*(2*n+2*s+2)) :
    60*(s-D) ≤ D := by
  have hp : 0 < n := by omega
  have dt : 20 ≤ D := by
    by_contra! h
    nlinarith
  have first : s ≤ 5*D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith [Nat.mul_le_mul_left s le,Nat.mul_le_mul_left D le]
  have second : 5*s ≤ 6*D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith [Nat.mul_le_mul first first, Nat.mul_le_mul_left D first,
      Nat.mul_le_mul_right D big]
  have near : n*(s-D) ≤ 2*D*D := by
    have add := Nat.sub_add_cancel ds
    nlinarith [Nat.mul_le_mul second second, Nat.mul_le_mul_left D second,
      Nat.mul_le_mul_right D dt, congrArg (n * ·) add]
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith [Nat.mul_le_mul_left D big]

lemma embed_tight (J : SimpleGraph W) (C : SimpleGraph V) (Q : Finset V) {n D : ℕ}
    (size : Fintype.card V = 2*n-1) (big : 120*D ≤ n)
    (scale : 12*n ≤ D*D) (dp : 0 < D) (q : Q.card = D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cl : ∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c)
    (ds : D ≤ Fintype.card W) (le : Fintype.card W ≤ n)
    (edges : J.edgeSet.ncard ≤ n+Fintype.card W+1)
    (low : ∀ x, 2*n ≤ Fintype.card W + D*J.degree x) :
    J.IsContained Cᶜ := by
  let s := Fintype.card W
  have dsum : (∑ a, J.degree a) ≤ 2*n+2*s+2 := by
    rw [sum_degrees_eq_twice_card_edges,show J.edgeFinset.card = J.edgeSet.ncard by
      rw [← coe_edgeFinset,Set.ncard_coe_finset]]
    dsimp [s]; omega
  have tight : 2*n*s ≤ s*s + D*(2*n+2*s+2) := calc
    _ = ∑ _ : W, 2*n := by simp [s,mul_comm]
    _ ≤ ∑ x : W, (s + D*J.degree x) := sum_le_sum fun a _ => low a
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ dsum) _
  have gap := short_gap big dp scale le ds tight
  have sd : s ≤ 2*D := by omega
  have cost : (∑ a : W, ((∑ _b : V, (0 : ℕ)) + D*J.degree a + Fintype.card W)) ≤
      D*(2*n+10*D) := by
    simp only [sum_const,smul_eq_mul,mul_zero,zero_add,sum_add_distrib,card_univ,← mul_sum]
    change D * _ + s*s ≤ _
    nlinarith [Nat.mul_le_mul_left D dsum,Nat.mul_le_mul sd sd,
      Nat.mul_le_mul_left D sd]
  obtain ⟨f,_,inj,ok⟩ := reservoir J C size big scale dp gap deg
    (fun x => (low x).trans (Nat.add_le_add_right sd _)) s univ Q (fun _ _ => 0) 0
    card_univ (by rw [q,card_univ]; exact ds) q.le
    (by rw [q,card_univ]; omega) cl (by simp [q]) cost
    (by simp) (by simp)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,fun a b h => inj (mem_univ a) (mem_univ b) h⟩,?_⟩
  intro a b e
  exact (compl_adj C _ _).mpr ⟨fun h => e.ne (inj (mem_univ a) (mem_univ b) h),
    ok _ (mem_univ _) _ (mem_univ _) e⟩

/- The contraction and one-point extension are adapted from our PR #324634. -/
/-- Contract one edge. The cost in edges is at least one and the cost
in vertices is exactly one, even in the presence of common neighbours.
The output is a placement with exactly the specified collision. -/
lemma fold_edge {W V : Type} [Fintype W] (J : SimpleGraph W) (B : SimpleGraph V)
    (conn : J.Connected) {x y : W} (e : J.Adj x y)
    (ih : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U + 1 = Fintype.card W → K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard →
      K.IsContained B) :
    ∃ f : W → V, f x = f y ∧
      (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
      (∀ a b, J.Adj a b → f a ≠ f b → B.Adj (f a) (f b)) := by
  classical
  let U := {w : W // w ≠ x}
  let p (a : W) : U := if h : a ≠ x then ⟨a,h⟩ else ⟨y,e.ne.symm⟩
  have px : p x = p y := by simp [p, e.ne.symm]
  have back (w : U) : p w.val = w := by simp [p,w.property]
  let S := J.edgeSet \ {s(x,y)}
  let K := fromEdgeSet (Sym2.map p '' S)
  have step (a b : W) (ab : J.Adj a b) (ne : p a ≠ p b) : K.Adj (p a) (p b) := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨s(a,b), ⟨ab, ?_⟩, rfl⟩, ne⟩
    intro bad
    have eq := congrArg (Sym2.map p) (show s(a,b) = s(x,y) from bad)
    rw [Sym2.map_mk, Sym2.map_mk, px, Sym2.eq_iff] at eq
    rcases eq with h | h <;> exact ne (h.1.trans h.2.symm)
  have lift {a b : W} (q : J.Walk a b) : K.Reachable (p a) (p b) := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c ab _ rest =>
      by_cases h : p a = p b
      · rw [h]; exact rest
      exact (step a b ab h).reachable.trans rest
  have kc : K.Connected := by
    refine (connected_iff K).mpr ⟨?_, ⟨p y⟩⟩
    intro a b
    obtain ⟨q⟩ := conn a.val b.val
    simpa only [back] using lift q
  have edge : K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard := by
    have hl : K.edgeSet ⊆ Sym2.map p '' S := by
      unfold K
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have bound : K.edgeSet.ncard ≤ S.ncard := (Set.ncard_le_ncard hl).trans
      (Set.ncard_image_le (f := Sym2.map p) (s := S))
    exact (Nat.add_le_add_right bound 1).trans_eq
      (Set.ncard_sdiff_singleton_add_one (show s(x,y) ∈ J.edgeSet from e))
  have size : Fintype.card U + 1 = Fintype.card W := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    change Fintype.card {a // ¬ a = x} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp (ih U K kc size edge)
  refine ⟨fun a => f (p a), congrArg f px, ?_, ?_⟩
  · intro a b ha hb h
    have t := congrArg Subtype.val (f.injective h)
    simpa only [p, dif_pos ha, dif_pos hb] using t
  · intro a b h ne
    exact hf (step a b h (fun eq => ne (congrArg f eq)))

/-- Choose a fresh position for one end, optionally avoiding a position
already chosen for the other end. Only external neighbours matter. -/
lemma fresh {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) (f : W → V) {x y : W}
    (e : J.Adj x y) (same : f x = f y) (T : Finset V) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (room : Fintype.card W + ((J.neighborSet x).ncard - 1) * D + T.card ≤ Fintype.card V) :
    ∃ p, p ∉ T ∧ (∀ w, p ≠ f w) ∧
      ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w) := by
  classical
  let A := (Finset.univ.erase x).image f
  let L := (J.neighborFinset x).erase y
  let B := L.biUnion (fun w => C.neighborFinset (f w))
  have la : A.card ≤ Fintype.card W - 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have ll : L.card = (J.neighborSet x).ncard - 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset J x y).mpr e)]
    simp [← Set.ncard_coe_finset]
  have lb : B.card ≤ L.card * D := by
    apply Finset.card_biUnion_le_card_mul
    intro w _
    simpa [← Set.ncard_coe_finset] using deg (f w)
  have total : (A ∪ B ∪ T).card < (Finset.univ : Finset V).card := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    have := Finset.card_union_le A B
    have := Finset.card_union_le (A ∪ B) T
    rw [ll] at lb
    rw [Finset.card_univ]
    omega
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  simp only [Finset.mem_union, not_or] at hp
  have free (w : W) : p ≠ f w := by
    intro h
    apply hp.1.1
    by_cases hw : w = x
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨e.ne.symm,Finset.mem_univ _⟩,
        by rw [← same, ← hw, ← h]⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩, h.symm⟩
  refine ⟨p,hp.2,free,fun w ne adj => (compl_adj C _ _).mpr ⟨free w, fun red => ?_⟩⟩
  exact hp.1.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr
    ⟨ne,(mem_neighborFinset J _ _).mpr adj⟩,(mem_neighborFinset C _ _).mpr red.symm⟩)

/-- One endpoint alone can be moved if its entire neighbourhood
does not have enough red capacity. -/
lemma single {W V : Type} [Fintype W] [Fintype V] (J : SimpleGraph W)
    (C : SimpleGraph V) {x y : W} (e : J.Adj x y) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (room : Fintype.card W + (J.neighborSet x).ncard * D ≤ Fintype.card V) :
    J.IsContained Cᶜ := by
  classical
  have cap : (C.neighborFinset (f y)).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg (f y)
  have pos := Set.ncard_sdiff_singleton_add_one (show y ∈ J.neighborSet x from e)
  rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ J.neighborSet x from e)] at pos
  have m := congrArg (fun i => i * D) pos
  simp only [Nat.add_mul, one_mul] at m
  obtain ⟨p,hp,fp,lp⟩ := fresh J C f e same (C.neighborFinset (f y)) D deg (by omega)
  have ok (w : W) (hw : J.Adj x w) : Cᶜ.Adj p (f w) := by
    by_cases h : w = y
    · subst w
      exact (compl_adj C _ _).mpr ⟨fp _,fun r => hp ((mem_neighborFinset C _ _).mpr r.symm)⟩
    exact lp w h hw
  let g (a : W) := if a = x then p else f a
  have one : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a = x
  · subst a; simpa [g,ab.ne.symm] using ok _ ab
  by_cases bx : b = x
  · subst b; simpa [g,ab.ne] using (ok _ ab.symm).symm
  simpa only [g,if_neg ax,if_neg bx] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

/-- A linear upper bound on the maximum red degree suffices once the host
has a blue clique of order D with D² at least 12n. -/
theorem sparse {n D : ℕ} (C : SimpleGraph V) (Q : Finset V)
    (size : Fintype.card V = 2*n-1) (big : 120*D ≤ n)
    (scale : 12*n ≤ D*D) (dp : 0 < D) (q : Q.card = D)
    (deg : ∀ y, (C.neighborFinset y).card ≤ D)
    (cl : ∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c)
    (G : SimpleGraph (Fin n)) (gc : G.Connected) (ge : G.edgeSet.ncard ≤ 2*n+1) :
    G.IsContained Cᶜ := by
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ D
      · have hh : Fintype.card X ≤ Fintype.card ↥Q := by simpa [q] using sm
        let f := (Fintype.equivFin X).toEmbedding.trans
          ((Fin.castLEEmb hh).trans (Fintype.equivFin ↥Q).symm.toEmbedding)
        let g := f.trans (Function.Embedding.subtype _)
        refine isContained_iff_exists_le_comap.mpr ⟨g,?_⟩
        intro a b e
        exact (compl_adj C _ _).mpr ⟨g.injective.ne e.ne,cl _ (f a).property _ (f b).property⟩
      by_contra bad
      apply bad
      apply embed_tight J C Q size big scale dp q deg cl (by omega) (by omega) (by omega)
      intro x
      by_contra! few
      have ne : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
      obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e (by
        intro Y _ K kc s' b'
        exact ih (Fintype.card Y) (by omega) Y K rfl (by omega) kc (by omega))
      apply bad
      refine single J C e D ?_ f eq inj blue ?_
      · intro v
        simpa [← Set.ncard_coe_finset] using deg v
      · have d : (J.neighborSet x).ncard = J.degree x := by
          rw [← card_neighborFinset_eq_degree]
          simp [← Set.ncard_coe_finset]
        rw [d,mul_comm,size]
        omega
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

-- The following two elementary lemmas are from the merged R1.H1.R1.
/-- The red neighbors of a vertex form a blue clique in a triangle-free host. -/
lemma embed_large_neighborhood {n m : ℕ} (G : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin m)) (hc : C.CliqueFree 3) (v : Fin m)
    (hv : n ≤ (C.neighborSet v).ncard) : G.IsContained Cᶜ := by
  classical
  have hn : n ≤ (C.neighborFinset v).card := by simpa [← Set.ncard_coe_finset] using hv
  let f := (C.neighborFinset v).orderEmbOfCardLe hn
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, ?_⟩
  intro x y hxy
  change Cᶜ.Adj (f x) (f y)
  rw [compl_adj]
  refine ⟨f.injective.ne (G.ne_of_adj hxy), fun had => ?_⟩
  have hmem (z : Fin n) : C.Adj v (f z) := (mem_neighborFinset C v _).mp
    ((C.neighborFinset v).orderEmbOfCardLe_mem hn z)
  exact hc _ (is3Clique_triple_iff.mpr ⟨hmem _, hmem _, had⟩)

/-- The standard complete bipartite obstruction. This argument adapts the
project proof of the Ramsey lower bound by @ldy985. -/
lemma bipartite_obstruction {n b : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hlt : b < 2 * n - 1)
    (hb : ∀ C : SimpleGraph (Fin b), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨
      G.IsContained Cᶜ) : False := by
  classical
  obtain ⟨v0⟩ := hG.nonempty
  have hn : 1 ≤ n := by have := v0.isLt; omega
  let bip : SimpleGraph (Fin b) := {
    Adj := fun i j => ¬ (i.1 < n - 1 ↔ j.1 < n - 1)
    symm := ⟨fun _ _ h h' => h h'.symm⟩
    loopless := ⟨fun _ h => h Iff.rfl⟩ }
  have bip_adj (i j : Fin b) : bip.Adj i j ↔ ¬ (i.1 < n - 1 ↔ j.1 < n - 1) := Iff.rfl
  rcases hb bip with h | h
  · obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    have h01 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
    have h12 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
    have h02 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by simp)
    rw [comap_adj, bip_adj] at h01 h12 h02
    tauto
  · obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    have key : ∀ u v : Fin n, G.Walk u v → ((f u).1 < n - 1 ↔ (f v).1 < n - 1) := by
      intro u v p
      induction p with
      | nil => exact Iff.rfl
      | cons hadj p ih =>
        have h1 := hf hadj
        rw [comap_adj, compl_adj, bip_adj] at h1
        exact (not_not.mp h1.2).trans ih
    have side : ∀ v : Fin n, ((f v0).1 < n - 1 ↔ (f v).1 < n - 1) := by
      intro v
      obtain ⟨p⟩ := hG.preconnected v0 v
      exact key v0 v p
    by_cases h0 : (f v0).1 < n - 1
    · let g : Fin n → Fin (n - 1) := fun v => ⟨(f v).1, (side v).mp h0⟩
      have hg : Function.Injective g := by
        intro x y hxy
        apply f.injective
        exact Fin.ext (by simpa [g] using hxy)
      have := Fintype.card_le_of_injective g hg
      simp at this
      omega
    · let g : Fin n → Fin (n - 1) := fun v =>
        ⟨(f v).1 - (n - 1), by
          have h1 := (f v).2
          have h2 : ¬ (f v).1 < n - 1 := fun h => h0 ((side v).mpr h)
          omega⟩
      have hg : Function.Injective g := by
        intro x y hxy
        have hx : ¬ (f x).1 < n - 1 := fun h => h0 ((side x).mpr h)
        have hy : ¬ (f y).1 < n - 1 := fun h => h0 ((side y).mpr h)
        have hxy' : (f x).1 - (n - 1) = (f y).1 - (n - 1) := by
          simpa [g] using hxy
        apply f.injective
        exact Fin.ext (by omega)
      have := Fintype.card_le_of_injective g hg
      simp at this
      omega

open Filter

/-- The classical off-diagonal Ramsey input, only for very small red
degrees. A clique of the least sufficient order can be taken. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2*n-1)),
  C.CliqueFree 3 → (∀ y, (C.neighborSet y).ncard ^ 2 < 12*n) →
  ∃ Q : Finset (Fin (2*n-1)), (∀ b ∈ Q, ∀ c ∈ Q, ¬ C.Adj b c) ∧
    12*n ≤ Q.card ^ 2 ∧ 120*Q.card ≤ n

/-- The residual embedding problem has a vertex of linear red degree. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  (∃ y, n < 120*(C.neighborSet y).ncard) →
  (∀ y, (C.neighborSet y).ncard < n) → G.IsContained Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1.H1 := by
  intro small large
  filter_upwards [small,large,eventually_ge_atTop 6] with n ram rest hn
  change 2*n+1 ≤ Erdos1182.F n
  apply Erdos1182.le_F
  · rw [Nat.choose_two_right]
    have hp := Nat.mul_le_mul_left n (show 5 ≤ n-1 by omega)
    omega
  intro G hG he
  have hall : ∀ C : SimpleGraph (Fin (2*n-1)),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by
    intro C
    by_cases hc : C.CliqueFree 3
    · right
      let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
      obtain ⟨v,_,hv⟩ := Finset.exists_max_image univ
        (fun w => (C.neighborSet w).ncard) univ_nonempty
      let D := (C.neighborSet v).ncard
      have deg (y) : (C.neighborSet y).ncard ≤ D := hv _ (mem_univ y)
      by_cases lg : n ≤ D
      · exact embed_large_neighborhood G C hc v lg
      by_cases lin : n < 120*D
      · exact rest G hG he C hc ⟨v,lin⟩ (fun y => (deg y).trans_lt (by omega))
      have bound (y) : (C.neighborFinset y).card ≤ D := by
        simpa [← Set.ncard_coe_finset] using deg y
      by_cases sq : 12*n ≤ D*D
      · have pos : 0 < D := Nat.pos_of_ne_zero (fun h => by rw [h] at sq; omega)
        apply sparse C (C.neighborFinset v) (Fintype.card_fin _) (by omega) sq pos
          (by simp [D,← Set.ncard_coe_finset]) bound _ G hG he
        intro b hb c hcc red
        exact hc _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C _ _).mp hb,
          (mem_neighborFinset C _ _).mp hcc,red⟩)
      obtain ⟨Q,blue,hq,qsmall⟩ := ram C hc (fun y => by
        rw [pow_two]
        exact (Nat.mul_le_mul (deg y) (deg y)).trans_lt (by omega))
      rw [pow_two] at hq
      have d : D ≤ Q.card := by nlinarith
      have pos : 0 < Q.card := Nat.pos_of_ne_zero (fun h => by rw [h] at hq; omega)
      exact sparse C Q (Fintype.card_fin _) qsmall hq pos rfl
        (fun y => (bound y).trans d) blue G hG he
    exact Or.inl ((not_cliqueFree_iff_top_isContained 3).mp hc)
  unfold Erdos1182.IsTriangleGood SimpleGraph.graphRamsey
  exact le_antisymm (Nat.sInf_le hall) (le_csInf ⟨_, hall⟩ (fun b hb => by
    by_contra! hlt
    exact bipartite_obstruction G hG hlt hb))

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3
